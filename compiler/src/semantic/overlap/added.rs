//! What a split reads that no statement of the source reads there: words it
//! needs before its leaves run, taken under no condition of the loop's body.
//!
//! A leaf that updates a family through a call is given a copy of the block
//! that holds it, with every cell at the operation's identity. The copy also
//! keeps the lengths and the `Box` pointers a helper may read: those of
//! [`kept`], which names them from the helper's declared row, so what is
//! copied and what is judged come from one list.
//!
//! The permission compares what the source reads, so a read a split adds may
//! meet a write of another iteration or statement. A checker says which do
//! ([`AddedConflict`]), for each loop that could split and each call; here
//! the ones of a loop or a callee that does not split are left out, and what
//! is left tells lowering which of two nested layers to give up.

use std::collections::{HashMap, HashSet};

use super::recognize::{
    CallProjection, argument_places, call_projection, nested_bodies, statement_value,
};
use super::storage::{CalleeBoundary, LedgerSource};
use super::{FunctionOverlap, SharedWrite, Split};
use crate::NodePath;
use crate::semantic::model::{
    CheckedEffectStep, CheckedFunction, CheckedMeasure, CheckedSetTarget, CheckedStatement,
    expression_children,
};
use crate::semantic::places::{PlaceMap, PlaceRoot, PlaceStep};

/// One step of the path to a word read early.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum KeptStep {
    Field(u32),
    /// One field of the payload of an enum's variant.
    Payload {
        variant: u32,
        field: u32,
    },
    /// `Box` content.
    Deref,
    /// Every element of a run. The word is read before the loop, where the
    /// source has not shown an index to be in range, and may not have
    /// computed it.
    Element,
}

/// The words a copy keeps along and at the end of one path: the measures of
/// each run the path enters by an element, each pointer it follows, and what
/// `end` says.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct KeptPath {
    pub(crate) steps: Vec<KeptStep>,
    pub(crate) end: KeptEnd,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum KeptEnd {
    Measure(CheckedMeasure),
    /// Every word the run the path names has beside its elements, and nothing
    /// of an element.
    Header,
    /// Every measure and pointer of what the path names, behind a pointer
    /// too. A copy ends at a pointer it holds: what that reaches is the
    /// original, unless it is a copy itself.
    Below,
}

impl KeptPath {
    /// The words that lead to the elements of the run at `steps`.
    pub(crate) fn run(steps: impl IntoIterator<Item = KeptStep>) -> Self {
        Self {
            steps: steps.into_iter().collect(),
            end: KeptEnd::Header,
        }
    }
}

/// The words a block keeps for one entry of a helper's declared row, below
/// what the argument names. What an enum payload holds has no kept word, and
/// neither has an entry of a shared map: the path ends above either.
pub(crate) fn kept(entry: &[CheckedEffectStep]) -> KeptPath {
    let mut steps = Vec::with_capacity(entry.len());
    // Whether the last step selects several elements, one of which a
    // subscript after it selects.
    let mut selected = false;
    for step in entry {
        let within = std::mem::replace(&mut selected, several(step));
        steps.push(match step {
            CheckedEffectStep::Field(field) => KeptStep::Field(*field),
            CheckedEffectStep::Deref => KeptStep::Deref,
            CheckedEffectStep::Index(_)
            | CheckedEffectStep::Page(_)
            | CheckedEffectStep::Range { .. }
            | CheckedEffectStep::Part(_)
                if within =>
            {
                continue;
            }
            CheckedEffectStep::Index(_)
            | CheckedEffectStep::Page(_)
            | CheckedEffectStep::Range { .. }
            | CheckedEffectStep::Part(_) => KeptStep::Element,
            CheckedEffectStep::Measure(measure) => {
                return KeptPath {
                    steps,
                    end: KeptEnd::Measure(*measure),
                };
            }
            CheckedEffectStep::Payload { .. } => break,
        });
    }
    KeptPath {
        steps,
        end: KeptEnd::Below,
    }
}

/// Whether `step` selects several elements, one of which a subscript after it
/// selects.
const fn several(step: &CheckedEffectStep) -> bool {
    matches!(
        step,
        CheckedEffectStep::Page(_) | CheckedEffectStep::Range { .. } | CheckedEffectStep::Part(_)
    )
}

/// The position in `entry`, a written entry of a callee's row, of each step
/// that selects elements of a run. A split in the callee that updates those
/// elements takes the run's length, which the entry does not name.
pub(crate) fn run_positions(entry: &[CheckedEffectStep]) -> Vec<usize> {
    (0..entry.len())
        .filter(|at| {
            matches!(
                entry[*at],
                CheckedEffectStep::Index(_)
                    | CheckedEffectStep::Page(_)
                    | CheckedEffectStep::Range { .. }
                    | CheckedEffectStep::Part(_)
            ) && !at
                .checked_sub(1)
                .is_some_and(|above| several(&entry[above]))
        })
        .collect()
}

/// The path `steps` of an entry take, its subscripts left out.
pub(crate) fn run_path(steps: &[CheckedEffectStep]) -> Vec<KeptStep> {
    let mut path = Vec::with_capacity(steps.len());
    for (at, step) in steps.iter().enumerate() {
        path.push(match step {
            CheckedEffectStep::Field(field) => KeptStep::Field(*field),
            CheckedEffectStep::Payload { variant, field } => KeptStep::Payload {
                variant: *variant,
                field: *field,
            },
            CheckedEffectStep::Deref => KeptStep::Deref,
            _ if at
                .checked_sub(1)
                .is_some_and(|above| several(&steps[above])) =>
            {
                continue;
            }
            _ => KeptStep::Element,
        });
    }
    path
}

/// One word a copy keeps, or several: the steps that lead to it, and which it
/// is of what they name.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct CopiedWord {
    pub(crate) steps: Vec<KeptStep>,
    pub(crate) end: CopiedEnd,
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum CopiedEnd {
    Measure(CheckedMeasure),
    /// The pointer of the `Box` there.
    Pointer,
    /// Any word there or below, where they are not told apart.
    Below,
}

impl CopiedWord {
    /// Whether a copy that keeps `end` at the end of the path `steps` may
    /// keep this word: along the path, at its end, or below it.
    fn kept_by(&self, steps: &[KeptStep], end: KeptEnd) -> bool {
        if let Some(rest) = steps.strip_prefix(self.steps.as_slice())
            && let Some(next) = rest.first()
        {
            return match self.end {
                CopiedEnd::Measure(_) => *next == KeptStep::Element,
                CopiedEnd::Pointer => *next == KeptStep::Deref,
                CopiedEnd::Below => true,
            };
        }
        let Some(below) = self.steps.strip_prefix(steps) else {
            return false;
        };
        match end {
            KeptEnd::Below => true,
            _ if !below.is_empty() => false,
            KeptEnd::Measure(measure) => {
                matches!(self.end, CopiedEnd::Below) || self.end == CopiedEnd::Measure(measure)
            }
            KeptEnd::Header => self.end != CopiedEnd::Pointer,
        }
    }
}

/// How many of `steps` select elements.
fn subscripts(steps: &[KeptStep]) -> usize {
    steps
        .iter()
        .filter(|step| **step == KeptStep::Element)
        .count()
}

/// A word, or the words, an overlapped execution reads early.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum AddedRead {
    /// What a split of the loop at `inner` reads at its start to give each
    /// leaf its own cells of what `update` writes: the length of the run, the
    /// pointers to it, and what a copied block keeps.
    Loop {
        inner: NodePath,
        update: SharedWrite,
    },
    /// The `Box` pointers loaded where the reference at the node is formed.
    Formation(NodePath),
    /// The length of the run at `run` below what an argument of the call
    /// names, from which a split in the callee takes its count.
    Call {
        call: NodePath,
        argument: usize,
        run: Vec<KeptStep>,
    },
    /// A word below what an argument of the call names that a copy made for a
    /// leaf in the callee may keep. The copy keeps it of every element below
    /// the argument it is made for, where the row names it of one: the first
    /// `exact` subscripts of the word are above that argument and as the row
    /// has them, and each later one stands for every element.
    Copy {
        call: NodePath,
        argument: usize,
        exact: usize,
        word: CopiedWord,
    },
}

/// A read an overlapped execution adds to one member of a layer that is not
/// shown apart from a write of another.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct AddedConflict {
    pub(crate) read: AddedRead,
    /// The statement or call that writes; none where nothing was compared.
    pub(crate) write: Option<NodePath>,
}

/// An [`AddedConflict`] between two statements of a run, the earlier first,
/// each by the node its [`super::Site`] has.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct AddedPair {
    pub(crate) first: NodePath,
    pub(crate) second: NodePath,
    pub(crate) conflict: AddedConflict,
}

/// An [`AddedConflict`] whose read a loop that splits makes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct AddedRefusal {
    pub(crate) conflict: AddedConflict,
    /// The loop whose split reads the word, in this function or a callee; the
    /// overlapped loop itself for a formation.
    pub(crate) reader: NodePath,
    /// What a report says of it, prepared while the source is at hand.
    pub(crate) ledger: String,
}

/// Two statements of a run that may not be handed out together, since a split
/// in one reads what the other writes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct RefusedPair {
    pub(crate) first: NodePath,
    pub(crate) second: NodePath,
    pub(crate) refusal: AddedRefusal,
}

/// Which loops split, asked of a read that only a split makes.
pub(super) struct Readers<'f> {
    functions: &'f [CheckedFunction],
    boundaries: &'f [CalleeBoundary],
    overlaps: &'f [FunctionOverlap],
    places: HashMap<u32, PlaceMap>,
}

impl<'f> Readers<'f> {
    pub(super) fn new(
        functions: &'f [CheckedFunction],
        boundaries: &'f [CalleeBoundary],
        overlaps: &'f [FunctionOverlap],
    ) -> Self {
        Self {
            functions,
            boundaries,
            overlaps,
            places: HashMap::new(),
        }
    }

    /// `conflict`, of a layer of the function numbered `function`, where the
    /// read it names is made: `layer` is the overlapped loop, for a formation
    /// in it.
    pub(super) fn refusal(
        &mut self,
        function: usize,
        layer: Option<&NodePath>,
        conflict: AddedConflict,
    ) -> Option<AddedRefusal> {
        let reader = match &conflict.read {
            AddedRead::Loop { inner, update } => self
                .overlaps
                .get(function)?
                .loops
                .iter()
                .find(|counted| {
                    counted.statement == *inner
                        && matches!(&counted.split, Split::Described { indexed, .. }
                            if indexed.iter().any(|family| family.updates.contains(update)))
                })
                .map(|counted| counted.statement.clone()),
            AddedRead::Formation(_) => layer.cloned(),
            // A call this body does not hold is not known to read nothing.
            AddedRead::Call {
                call,
                argument,
                run,
            } => match self.target(function, call)? {
                Some(target) => self.reader(target, *argument, run.clone(), &mut HashSet::new()),
                None => Some(call.clone()),
            },
            AddedRead::Copy {
                call,
                argument,
                exact,
                word,
            } => match self.target(function, call)? {
                Some(target) => self.copier(
                    target,
                    *argument,
                    (*exact, word.clone()),
                    &mut HashSet::new(),
                ),
                None => Some(call.clone()),
            },
        }?;
        Some(AddedRefusal {
            conflict,
            reader,
            ledger: String::new(),
        })
    }

    /// The function the call at `call` of the function numbered `function`
    /// enters; none inside where its body holds no such call.
    fn target(&self, function: usize, call: &NodePath) -> Option<Option<u32>> {
        let body = self.functions.get(function)?.body.as_deref()?;
        Some(
            calls(body)
                .into_iter()
                .find(|made| made.call == call)
                .map(|made| made.target.0),
        )
    }

    /// A loop whose split copies `word`, below what the parameter `parameter`
    /// of `function` names, for a leaf's helper: in it or in what it calls.
    /// The first `exact` subscripts of the word are above what the helper is
    /// given.
    fn copier(
        &mut self,
        function: u32,
        parameter: usize,
        (exact, word): (usize, CopiedWord),
        asked: &mut HashSet<(u32, usize, usize, CopiedWord)>,
    ) -> Option<NodePath> {
        if !asked.insert((function, parameter, exact, word.clone())) {
            return None;
        }
        let functions = self.functions;
        let checked = functions.get(function as usize)?;
        let body = checked.body.as_deref()?;
        let root = PlaceRoot::Binding(checked.parameters.get(parameter)?.binding);
        for counted in &self.overlaps.get(function as usize)?.loops {
            let Split::Described { indexed, .. } = &counted.split else {
                continue;
            };
            let copied = indexed
                .iter()
                .flat_map(|family| &family.calls)
                .filter(|call| call.actual.root == root)
                .any(|call| {
                    let Some(given) = Given::of(&call.actual.path) else {
                        return true;
                    };
                    (word.end == CopiedEnd::Below || given.exact == exact)
                        && call.kept.iter().any(|kept| {
                            names(&call.actual.path, &kept.steps)
                                .is_none_or(|steps| word.kept_by(&steps, kept.end))
                        })
                });
            if copied {
                return Some(counted.statement.clone());
            }
        }
        let places = self
            .places
            .entry(function)
            .or_insert_with(|| PlaceMap::for_function(checked));
        let mut below = Vec::new();
        for call in calls(body) {
            let Some(callee) = functions.get(call.target.0 as usize) else {
                continue;
            };
            for (argument, formal) in callee.parameters.iter().enumerate() {
                if !formal.mode.is_reference() {
                    continue;
                }
                let named = call
                    .arguments
                    .get(argument)
                    .and_then(|actual| argument_places(places, actual));
                let any = || {
                    (
                        0,
                        CopiedWord {
                            steps: Vec::new(),
                            end: CopiedEnd::Below,
                        },
                    )
                };
                let inner = match named {
                    None => vec![any()],
                    Some(named) => named
                        .iter()
                        .filter(|place| place.root == root)
                        .filter_map(|place| match Given::of(&place.path) {
                            Some(given) => given.below((exact, &word)),
                            None => Some(any()),
                        })
                        .collect(),
                };
                below.extend(
                    inner
                        .into_iter()
                        .map(|word| (call.target.0, argument, word)),
                );
            }
        }
        below
            .into_iter()
            .find_map(|(callee, argument, word)| self.copier(callee, argument, word, asked))
    }

    /// A loop whose split updates elements of the run at `run` below what the
    /// parameter `parameter` of `function` names, in it or in what it calls.
    /// Two subscripts may select one element, and what is not resolved may be
    /// the run.
    fn reader(
        &mut self,
        function: u32,
        parameter: usize,
        run: Vec<KeptStep>,
        asked: &mut HashSet<(u32, usize, Vec<KeptStep>)>,
    ) -> Option<NodePath> {
        if !asked.insert((function, parameter, run.clone())) {
            return None;
        }
        let functions = self.functions;
        let checked = functions.get(function as usize)?;
        let body = checked.body.as_deref()?;
        let root = PlaceRoot::Binding(checked.parameters.get(parameter)?.binding);
        let places = self
            .places
            .entry(function)
            .or_insert_with(|| PlaceMap::for_function(checked));
        for counted in &self.overlaps.get(function as usize)?.loops {
            let Split::Described { indexed, .. } = &counted.split else {
                continue;
            };
            for family in indexed {
                let named = places.resolve(family.root.root, &family.root.place_path());
                if named.is_empty()
                    || named.iter().any(|place| {
                        place.root == root && names(&place.path, &[]).is_none_or(|path| path == run)
                    })
                {
                    return Some(counted.statement.clone());
                }
            }
        }
        let mut below = Vec::new();
        for call in calls(body) {
            let Some(callee) = functions.get(call.target.0 as usize) else {
                continue;
            };
            let boundary = self.boundaries.get(call.target.0 as usize);
            for (argument, formal) in callee.parameters.iter().enumerate() {
                if !formal.mode.is_reference() {
                    continue;
                }
                let named = call
                    .arguments
                    .get(argument)
                    .and_then(|actual| argument_places(places, actual));
                let writes = call.formal_effects.map_or_else(
                    || boundary.map_or(&[][..], |boundary| boundary.writes.as_slice()),
                    |row| row.writes.as_slice(),
                );
                for entry in writes
                    .iter()
                    .filter(|entry| entry.root == formal.declaration)
                {
                    for at in run_positions(&entry.steps) {
                        let inner = run_path(&entry.steps[..at]);
                        let same = named.as_ref().is_none_or(|named| {
                            named.iter().any(|place| {
                                place.root == root
                                    && names(&place.path, &inner).is_none_or(|path| path == run)
                            })
                        });
                        if same {
                            below.push((call.target.0, argument, inner));
                        }
                    }
                }
            }
        }
        below
            .into_iter()
            .find_map(|(callee, argument, inner)| self.reader(callee, argument, inner, asked))
    }
}

/// What an argument names, as a path: what a copy made for it starts at.
struct Given {
    steps: Vec<KeptStep>,
    /// How many of its subscripts select one element.
    exact: usize,
    /// Whether it is a range, whose elements its last step selects.
    range: bool,
}

impl Given {
    fn of(path: &[PlaceStep]) -> Option<Self> {
        let steps = names(path, &[])?;
        let range = path.last().is_some_and(selects_several);
        Some(Self {
            exact: subscripts(&steps) - usize::from(range),
            steps,
            range,
        })
    }

    /// `word`, whose first `exact` subscripts are as a row has them, below
    /// this argument; none where a copy made for it or below it keeps no
    /// such word.
    fn below(&self, (exact, word): (usize, &CopiedWord)) -> Option<(usize, CopiedWord)> {
        let Some(rest) = word.steps.strip_prefix(self.steps.as_slice()) else {
            // The argument is below what the word stands for.
            return (word.end == CopiedEnd::Below && self.steps.starts_with(&word.steps)).then(
                || {
                    (
                        0,
                        CopiedWord {
                            steps: Vec::new(),
                            end: CopiedEnd::Below,
                        },
                    )
                },
            );
        };
        let exact = if word.end == CopiedEnd::Below {
            exact.saturating_sub(self.exact)
        } else {
            exact.checked_sub(self.exact)?
        };
        let mut steps = Vec::with_capacity(rest.len() + 1);
        if self.range {
            steps.push(KeptStep::Element);
        }
        steps.extend_from_slice(rest);
        Some((
            exact,
            CopiedWord {
                steps,
                end: word.end,
            },
        ))
    }
}

/// Whether `step` selects several elements, one of which a subscript after it
/// selects.
const fn selects_several(step: &PlaceStep) -> bool {
    matches!(
        step,
        PlaceStep::Page(_) | PlaceStep::Range(_) | PlaceStep::Part(_) | PlaceStep::Entries(_)
    )
}

/// The path a place's steps and then `below` take, its subscripts left out;
/// none where one of them is not known.
fn names(path: &[PlaceStep], below: &[KeptStep]) -> Option<Vec<KeptStep>> {
    let mut steps = Vec::with_capacity(path.len() + below.len());
    let mut several = false;
    for step in path {
        let within = std::mem::replace(&mut several, selects_several(step));
        steps.push(match step {
            PlaceStep::Field(field) => KeptStep::Field(*field),
            PlaceStep::Payload { variant, field } => KeptStep::Payload {
                variant: *variant,
                field: *field,
            },
            PlaceStep::Deref => KeptStep::Deref,
            PlaceStep::Index(_)
            | PlaceStep::Page(_)
            | PlaceStep::Range(_)
            | PlaceStep::Part(_)
            | PlaceStep::Entries(_)
                if within =>
            {
                continue;
            }
            PlaceStep::Index(_)
            | PlaceStep::Page(_)
            | PlaceStep::Range(_)
            | PlaceStep::Part(_)
            | PlaceStep::Entries(_) => KeptStep::Element,
            PlaceStep::Descendant(_) | PlaceStep::Measure(_) => return None,
        });
    }
    // A range is a run of its own: what an argument that is one passes has
    // its length beside it.
    let below = match below {
        [KeptStep::Element, rest @ ..] if several => rest,
        below => below,
    };
    steps.extend_from_slice(below);
    Some(steps)
}

/// Every call `statements` make, at any depth.
fn calls(statements: &[CheckedStatement]) -> Vec<CallProjection<'_>> {
    let mut found = Vec::new();
    let mut blocks = vec![statements];
    while let Some(block) = blocks.pop() {
        for statement in block {
            let mut pending = statement_value(statement).into_iter().collect::<Vec<_>>();
            match statement {
                CheckedStatement::Set { target, .. } => match target {
                    CheckedSetTarget::Place(_) => {}
                    CheckedSetTarget::RangeIndex(target) => pending.extend(target.offsets()),
                    CheckedSetTarget::Storage(target) => pending.extend(target.offsets()),
                },
                CheckedStatement::CountedRange { lower, upper, .. } => {
                    pending.extend([lower, upper.as_ref()]);
                }
                CheckedStatement::Atomic { targets, guard, .. } => {
                    pending.extend(targets.iter().map(|target| target.handle.as_ref()));
                    pending.extend(guard.as_deref());
                }
                _ => {}
            }
            while let Some(expression) = pending.pop() {
                found.extend(call_projection(expression));
                pending.extend(expression_children(expression));
            }
            blocks.extend(nested_bodies(statement));
        }
    }
    found
}

/// What a report says of `refusal`: the read, the loop whose split makes it
/// and the write.
pub(super) fn ledger<Source: LedgerSource>(
    refusal: &AddedRefusal,
    source: &Source,
) -> Result<String, Source::Error> {
    let cited = |node: &NodePath| -> Result<String, Source::Error> {
        let text = source.spelling(node)?;
        let words = text.split_whitespace().collect::<Vec<_>>().join(" ");
        let shown = words.chars().take(SPELLED).collect::<String>();
        let cut = if shown.len() < words.len() {
            " ..."
        } else {
            ""
        };
        Ok(format!("`{shown}{cut}`"))
    };
    let (path, line) = source.location(&refusal.reader)?;
    let read = match &refusal.conflict.read {
        AddedRead::Loop { update, .. } => format!(
            "the split of the loop at {path}:{line} first reads the lengths and pointers of what {} updates",
            cited(&update.node)?
        ),
        AddedRead::Formation(node) => format!(
            "forming {} in the loop at {path}:{line} loads the pointer of a Box",
            cited(node)?
        ),
        AddedRead::Call { call, .. } => format!(
            "the split of the loop at {path}:{line}, reached by {}, first reads the length of what it updates",
            cited(call)?
        ),
        AddedRead::Copy { call, .. } => format!(
            "the split of the loop at {path}:{line}, reached by {}, first reads a length or pointer of every element of what it copies",
            cited(call)?
        ),
    };
    Ok(match &refusal.conflict.write {
        Some(write) => {
            let (path, line) = source.location(write)?;
            format!("{read}, which {} at {path}:{line} may write", cited(write)?)
        }
        None => format!("{read}, which was not compared with the other writes"),
    })
}

/// How many characters of a statement a report shows.
const SPELLED: usize = 60;
