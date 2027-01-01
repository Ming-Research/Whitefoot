//! The one path comparison [OWN-7, WIN-2] the write, call, storage-row and
//! loop-header rules read: how a read path stands to a written one, with the
//! conditions under which they meet instead of a proof.
//!
//! Where the structural judgment (`places::places_overlap`) separates two steps only by a proved
//! answer, this comparison gives the negation of that answer as a condition and leaves it to the
//! derivation; where the structural judgment separates them without one, it answers disjoint; every
//! pair its table does not list may overlap. A condition relates integers only: two map keys of
//! different classes, or a key beside another step, may overlap with no condition, since two key
//! sets can hold one key at different positions. The unknown steps of a loop-carried reference are
//! one place where both paths take the same ones [REF-1]; beside any other step they may overlap. A
//! range's `len` is the difference of the endpoints its formation captured [REF-4], immutable
//! values [OWN-7], so no storage holds it and no write reaches it.
//!
//! [`compare`] stands one path beside another and gives every condition of
//! the two together, which a write's conditional value holds. The places of
//! two references are compared as nodes of the one graph of the state's
//! places (`semantic::place_graph`), each position judged on its own by the
//! same table of steps ([`position`]) [OWN-7].

use std::collections::{HashMap, HashSet};
use std::convert::Infallible;

use super::values::{Condition, Step, ValueId};
use crate::ir::IrRootId;
use crate::semantic::model::CheckedMeasure;
use crate::semantic::place_graph::{self, Judge, PlaceGraph, PlaceId, Position};
use crate::semantic::places::{WindowPart, parts_overlap};

/// How a read path stands to a written path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Overlap {
    /// No storage of the read path is written.
    Disjoint,
    /// The read path may overlap the written one, and nothing says where.
    Possible,
    /// An unknown target may change the read under any one of these
    /// conjunctions, one per possible alignment of its suffix [STATE-3].
    Alternatives(Vec<Vec<Condition>>),
    /// Where every condition holds, the two paths meet as `meet` says, and
    /// elsewhere they are disjoint.
    Meet {
        conditions: Vec<Condition>,
        meet: Meet,
    },
}

/// How two paths that meet stand to each other.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Meet {
    /// The read path is the written one.
    Equal,
    /// The read path lies below the written one, from this position on.
    Below(usize),
    /// The read path lies above the written one.
    Prefix,
    /// The two meet, and no later step can align them: the read path's
    /// value is new.
    Stop,
}

/// One step pair's answer.
enum Pair {
    Same,
    Disjoint,
    MayOverlap,
    /// They select one storage where the condition holds, and the walk goes
    /// on.
    If(Condition),
    /// They may share storage where the condition holds, and the walk stops.
    IfThenStop(Condition),
    /// The read step contains the written one.
    Contains,
}

/// How the path `read` stands to the path `written`, below one root.
pub(crate) fn compare(read: &[Step], written: &[Step]) -> Overlap {
    if range_length(read) || range_length(written) {
        return Overlap::Disjoint;
    }
    let mut conditions = Vec::new();
    for (read_step, written_step) in read.iter().zip(written) {
        match value_pair(*read_step, *written_step) {
            Pair::Same => {}
            Pair::Disjoint => return Overlap::Disjoint,
            Pair::If(condition) => conditions.push(condition),
            Pair::IfThenStop(condition) => {
                conditions.push(condition);
                return Overlap::Meet {
                    conditions,
                    meet: Meet::Stop,
                };
            }
            Pair::MayOverlap => {
                return if conditions.is_empty() {
                    Overlap::Possible
                } else {
                    Overlap::Meet {
                        conditions,
                        meet: Meet::Stop,
                    }
                };
            }
            Pair::Contains => {
                return Overlap::Meet {
                    conditions,
                    meet: Meet::Prefix,
                };
            }
        }
    }
    let meet = match read.len().cmp(&written.len()) {
        std::cmp::Ordering::Equal => Meet::Equal,
        std::cmp::Ordering::Greater => Meet::Below(written.len()),
        std::cmp::Ordering::Less => Meet::Prefix,
    };
    Overlap::Meet { conditions, meet }
}

/// Whether `path` reads the `len` of a range or of a selection of entries,
/// which is no storage [REF-4, SHARE-2].
const fn range_length(path: &[Step]) -> bool {
    matches!(
        path,
        [
            ..,
            Step::Range { .. } | Step::Entries(_),
            Step::Measure(CheckedMeasure::Length)
        ]
    )
}

/// [`pair`] where the question is what a read finds: a payload is read only
/// where its variant is held, which a write of another variant's payload
/// neither is reached under nor changes [STATE-3].
fn value_pair(read: Step, written: Step) -> Pair {
    match (read, written) {
        (
            Step::Payload { variant: read, .. },
            Step::Payload {
                variant: written, ..
            },
        ) if read != written => Pair::Disjoint,
        _ => pair(read, written, &|_| true).0,
    }
}

/// The answer for one step of the read path beside the written path's step
/// at the same position, and whether a condition's first operand group comes
/// from the read step. A value both steps name is one storage only where
/// `same` says so.
fn pair(read: Step, written: Step, same: &dyn Fn(ValueId) -> bool) -> (Pair, bool) {
    let answer = match (read, written) {
        (Step::Field(left), Step::Field(right)) => {
            if left == right {
                Pair::Same
            } else {
                Pair::Disjoint
            }
        }
        (
            Step::Payload {
                variant: left_variant,
                field: left_field,
            },
            Step::Payload {
                variant: right_variant,
                field: right_field,
            },
        ) => {
            if left_variant != right_variant {
                Pair::MayOverlap
            } else if left_field == right_field {
                Pair::Same
            } else {
                Pair::Disjoint
            }
        }
        (Step::Deref, Step::Deref) | (Step::All, Step::All) | (Step::Tag, Step::Tag) => Pair::Same,
        // A write of a payload field leaves the variant its value holds.
        (Step::Tag, Step::Payload { .. }) | (Step::Payload { .. }, Step::Tag) => Pair::Disjoint,
        (Step::Index(left), Step::Index(right)) => {
            if left == right && same(left) {
                Pair::Same
            } else {
                Pair::If(Condition::Equal(left, right))
            }
        }
        // [OWN-7] two pages whose offsets are proved distinct are disjoint;
        // nothing below two that may be one is compared.
        (Step::Page(left), Step::Page(right)) => {
            if left == right && same(left) {
                Pair::Same
            } else {
                Pair::IfThenStop(Condition::Equal(left, right))
            }
        }
        (Step::Key(left), Step::Key(right))
        | (Step::Entries(left), Step::Entries(right))
        | (Step::Tail(left), Step::Tail(right))
            if left == right && same(left) =>
        {
            Pair::Same
        }
        (
            Step::Range {
                start: left_start,
                end: left_end,
            },
            Step::Range {
                start: right_start,
                end: right_end,
            },
        ) => {
            if left_start == right_start
                && left_end == right_end
                && same(left_start)
                && same(left_end)
            {
                Pair::Same
            } else {
                Pair::IfThenStop(Condition::RangesMeet {
                    left: (left_start, left_end),
                    right: (right_start, right_end),
                })
            }
        }
        (Step::Range { start, end }, Step::Index(index)) => {
            return (
                Pair::IfThenStop(Condition::Within { index, start, end }),
                false,
            );
        }
        (Step::Index(index), Step::Range { start, end }) => {
            Pair::IfThenStop(Condition::Within { index, start, end })
        }
        (
            Step::Part {
                part: left,
                length: Some(left_length),
            },
            Step::Part {
                part: right,
                length: Some(right_length),
            },
        ) if left_length == right_length && same(left_length) => {
            if left == right {
                Pair::Same
            } else if parts_overlap(left, right) {
                Pair::MayOverlap
            } else {
                Pair::Disjoint
            }
        }
        (
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                length: Some(length),
            },
            Step::Index(index),
        ) => {
            return (
                Pair::IfThenStop(Condition::AtOrPast { index, length }),
                false,
            );
        }
        (
            Step::Index(index),
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                length: Some(length),
            },
        ) => Pair::IfThenStop(Condition::AtOrPast { index, length }),
        (
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                length: Some(length),
            },
            Step::Range { start, end },
        ) => {
            return (
                Pair::IfThenStop(Condition::RangePast { start, end, length }),
                false,
            );
        }
        (
            Step::Range { start, end },
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                length: Some(length),
            },
        ) => Pair::IfThenStop(Condition::RangePast { start, end, length }),
        (Step::Measure(left), Step::Measure(right)) => {
            if left.support_word() == right.support_word() {
                Pair::Same
            } else {
                Pair::Disjoint
            }
        }
        (
            Step::Measure(_),
            Step::Index(_) | Step::Page(_) | Step::Range { .. } | Step::All | Step::Part { .. },
        )
        | (
            Step::Index(_) | Step::Page(_) | Step::Range { .. } | Step::All | Step::Part { .. },
            Step::Measure(_),
        ) => Pair::Disjoint,
        // A read of every element contains a written element or run.
        (Step::All, Step::Index(_) | Step::Range { .. } | Step::Page(_)) => Pair::Contains,
        // Everything else, an element read below a written `all` included,
        // may overlap.
        _ => Pair::MayOverlap,
    };
    (answer, true)
}

/// What a condition under which two steps meet comes to.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Answer {
    /// It never holds.
    Fails,
    /// It always holds.
    Holds,
    /// Neither is known.
    Open,
    /// A ceiling left it undecided.
    OverCeiling,
}

/// The lengths a page step's window had where each reference that names the
/// page was formed [REF-4]; `None` where one is not known.
pub(crate) type FormedUnder<'p> = Option<&'p [ValueId]>;

/// How two steps at one position stand, where `ask` says what the condition
/// under which they meet comes to, given with whether its first operand
/// group is the left step's: the left operand of `Equal` and `RangesMeet`,
/// the index of `Within` and `AtOrPast`, the run of `RangePast`, and the part
/// beside a page. A value both steps name is one storage only where `same`
/// says so.
///
/// `formed` gives what the pages of the left and of the right step were
/// formed under: a page ends at or below that length, so it is apart from a
/// window's `next` and `free` where each such length is at most the length
/// the part begins at [WIN-2].
pub(crate) fn position<F>(
    left: Step,
    right: Step,
    formed: [FormedUnder<'_>; 2],
    same: &dyn Fn(ValueId) -> bool,
    mut ask: impl FnMut(Condition, bool) -> Result<Answer, F>,
) -> Result<Position, F> {
    let beside = match (left, right) {
        (
            Step::Page(_),
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                length: Some(length),
            },
        ) => formed[0].map(|formed| (length, formed, false)),
        (
            Step::Part {
                part: WindowPart::Next | WindowPart::Free,
                length: Some(length),
            },
            Step::Page(_),
        ) => formed[1].map(|formed| (length, formed, true)),
        _ => None,
    };
    if let Some((length, formed, part_first)) = beside {
        let (mut apart, mut over) = (!formed.is_empty(), false);
        for formed in formed {
            let answer = ask(Condition::Less(length, *formed), part_first)?;
            apart &= answer == Answer::Fails;
            over |= answer == Answer::OverCeiling;
        }
        return Ok(if apart {
            Position::Apart
        } else {
            Position::Meet {
                surely: false,
                on: false,
                over,
            }
        });
    }
    let (pair, left_first) = pair(left, right, same);
    let (condition, on) = match pair {
        Pair::Same => return Ok(Position::SAME),
        Pair::Disjoint => return Ok(Position::Apart),
        Pair::Contains => {
            return Ok(Position::Meet {
                surely: true,
                on: false,
                over: false,
            });
        }
        Pair::MayOverlap => {
            return Ok(Position::Meet {
                surely: false,
                on: false,
                over: false,
            });
        }
        Pair::If(condition) => (condition, true),
        Pair::IfThenStop(condition) => (condition, false),
    };
    let answer = ask(condition, left_first)?;
    Ok(match answer {
        Answer::Fails => Position::Apart,
        Answer::Holds | Answer::Open | Answer::OverCeiling => Position::Meet {
            surely: answer == Answer::Holds,
            on,
            over: answer == Answer::OverCeiling,
        },
    })
}

/// The places of `node` that are storage: the `len` of a range or of a
/// selection of entries is none [REF-4, SHARE-2]; `None` where no place is left.
pub(crate) fn stored(graph: &mut PlaceGraph<IrRootId, Step>, node: PlaceId) -> Option<PlaceId> {
    let mut kept = Vec::new();
    for arm in graph.arms(node) {
        let Some((parent, step @ Step::Measure(CheckedMeasure::Length))) = graph.last(arm) else {
            kept.push(arm);
            continue;
        };
        let measured = graph
            .arms(parent)
            .into_iter()
            .filter(|above| {
                !matches!(
                    graph.last(*above),
                    Some((_, Step::Range { .. } | Step::Entries(_)))
                )
            })
            .collect::<Vec<_>>();
        if let Some(measured) = graph.join(measured) {
            kept.push(graph.step(measured, step));
        }
    }
    graph.join(kept)
}

/// The places of `node`, whose subscripts all have one unknown value, with
/// each element of a slice named as an element of the slice's base, which it
/// is at some subscript [REF-4]. So a write through a slice is compared with
/// a read of the base's elements below the subscript too. `named` keeps the
/// answer of each node met, as arms share what is above them, and the ranges
/// above one subscript are passed once each, as a slice of a joined slice
/// shares its base with the slices beside it.
pub(super) fn in_bases(
    graph: &mut PlaceGraph<IrRootId, Step>,
    node: PlaceId,
    named: &mut HashMap<PlaceId, PlaceId>,
) -> PlaceId {
    if let Some(known) = named.get(&node) {
        return *known;
    }
    let mut arms = Vec::new();
    for arm in graph.arms(node) {
        let Some((parent, step)) = graph.last(arm) else {
            arms.push(arm);
            continue;
        };
        let mut above = in_bases(graph, parent, named);
        if matches!(step, Step::Index(_)) {
            let mut bases = Vec::new();
            let mut pending = graph.arms(above);
            let mut met = pending.iter().copied().collect::<HashSet<_>>();
            while let Some(one) = pending.pop() {
                #[cfg(test)]
                place_graph::counted::add(1, 0);
                match graph.last(one) {
                    Some((base, Step::Range { .. })) => {
                        pending.extend(
                            graph
                                .arms(base)
                                .into_iter()
                                .filter(|below| met.insert(*below)),
                        );
                    }
                    _ => bases.push(one),
                }
            }
            above = graph.join(bases).unwrap_or(above);
        }
        arms.push(graph.step(above, step));
    }
    let answer = graph.join(arms).unwrap_or(node);
    named.insert(node, answer);
    answer
}

/// Whether some place of `left` may overlap one of `right`, whatever the
/// values of their subscripts: where [`compare`] finds not every pair of
/// their paths disjoint.
pub(crate) fn may_overlap(
    graph: &mut PlaceGraph<IrRootId, Step>,
    left: PlaceId,
    right: PlaceId,
) -> bool {
    may_meet(graph, left, right, &|_| false)
}

/// [`may_overlap`], where a condition `never` names is known to hold in no
/// state.
pub(crate) fn may_meet(
    graph: &mut PlaceGraph<IrRootId, Step>,
    left: PlaceId,
    right: PlaceId,
    never: &dyn Fn(&Condition) -> bool,
) -> bool {
    struct Unasked<'g> {
        graph: &'g PlaceGraph<IrRootId, Step>,
        never: &'g dyn Fn(&Condition) -> bool,
    }

    impl Judge for Unasked<'_> {
        type Root = IrRootId;
        type Step = Step;
        type Failure = Infallible;

        fn graph(&self) -> &PlaceGraph<IrRootId, Step> {
            self.graph
        }

        fn shares(&self, left: IrRootId, right: IrRootId) -> bool {
            left == right
        }

        fn position(&mut self, left: Step, right: Step) -> Result<Position, Infallible> {
            position(left, right, [None, None], &|_| true, |condition, _| {
                Ok(if (self.never)(&condition) {
                    Answer::Fails
                } else {
                    Answer::Open
                })
            })
        }
    }

    let (Some(left), Some(right)) = (stored(graph, left), stored(graph, right)) else {
        return false;
    };
    place_graph::stands(&mut Unasked { graph, never }, left, right)
        .map_or_else(|never| match never {}, |stands| stands.overlap)
}

/// Whether the path `read` below `root` lies above some place of `written`:
/// where [`compare`] says so of it and some path of theirs, whatever the
/// values of their subscripts.
pub(crate) fn above(
    graph: &mut PlaceGraph<IrRootId, Step>,
    root: IrRootId,
    read: &[Step],
    written: PlaceId,
) -> bool {
    if range_length(read) {
        return false;
    }
    let Some(written) = stored(graph, written) else {
        return false;
    };
    let mut aligned = Aligned {
        graph,
        root,
        read,
        tails: None,
        known: HashMap::new(),
        passed: HashMap::new(),
    };
    aligned.graph.along(written).into_iter().any(|one| {
        let Some((parent, step)) = aligned.graph.last(one) else {
            return false;
        };
        aligned.some(parent, read.len())
            || (1..=read.len()).any(|depth| {
                matches!(pair(read[depth - 1], step, &|_| true).0, Pair::Contains)
                    && aligned.some(parent, depth - 1)
            })
    })
}

/// Where the unknown steps of a written place may lead beside a read
/// path [STATE-3, STATE-5].
pub(crate) struct Tails {
    /// For each identity of unknown steps, the positions of the read path at
    /// which the place they end at may stand: those of its type.
    pub(crate) stands: HashMap<ValueId, Vec<usize>>,
    /// Whether unknown steps may also lead below the read path's end.
    pub(crate) below: bool,
}

/// Whether a loop's write of some place of `written` may change what the path
/// `read` below `root` finds, whatever the values of their subscripts
/// [STATE-5]. The steps after unknown ones are compared from each position
/// `tails` gives, which names every identity of unknown steps along
/// `written`.
pub(crate) fn may_change(
    graph: &mut PlaceGraph<IrRootId, Step>,
    root: IrRootId,
    read: &[Step],
    written: PlaceId,
    tails: &Tails,
) -> bool {
    let Some(written) = stored(graph, written) else {
        return false;
    };
    let mut aligned = Aligned {
        graph,
        root,
        read,
        tails: Some(tails),
        known: HashMap::new(),
        passed: HashMap::new(),
    };
    aligned.reached(written) || aligned.past(written)
}

/// The paths of a graph that agree with the first steps of a read path. Each
/// answer is kept by the node and the position it is asked at, so a walk's
/// work is bounded by the nodes and the read path's length, however many
/// paths the nodes join.
struct Aligned<'g> {
    graph: &'g PlaceGraph<IrRootId, Step>,
    root: IrRootId,
    read: &'g [Step],
    /// Where unknown steps may lead; `None` where they lead nowhere known.
    tails: Option<&'g Tails>,
    known: HashMap<(PlaceId, usize), bool>,
    passed: HashMap<PlaceId, bool>,
}

impl Aligned<'_> {
    /// Whether some path of `node` ends at the read path's position `depth`,
    /// each of its steps selecting the storage the read path's does, or doing
    /// so under a condition.
    fn some(&mut self, node: PlaceId, depth: usize) -> bool {
        self.fits(node, depth)
            && self
                .graph
                .arms(node)
                .into_iter()
                .any(|one| self.one(one, depth))
    }

    /// Whether a path of `node` may have `depth` steps: unknown ones are any
    /// number.
    fn fits(&self, node: PlaceId, depth: usize) -> bool {
        self.tails.is_some() || self.graph.fits(node, depth)
    }

    fn one(&mut self, one: PlaceId, depth: usize) -> bool {
        if !self.fits(one, depth) {
            return false;
        }
        if let Some(known) = self.known.get(&(one, depth)) {
            return *known;
        }
        #[cfg(test)]
        place_graph::counted::add(1, 0);
        let agrees = match (self.graph.last(one), self.tails, depth.checked_sub(1)) {
            (Some((parent, Step::Tail(end))), Some(tails), _) => {
                tails
                    .stands
                    .get(&end)
                    .is_some_and(|stands| stands.contains(&depth))
                    && (0..=depth).any(|above| self.some(parent, above))
            }
            (Some((parent, step)), _, Some(above)) => {
                matches!(value_pair(self.read[above], step), Pair::Same | Pair::If(_))
                    && self.some(parent, above)
            }
            (None, _, None) => self.graph.roots(one).contains(&self.root),
            _ => false,
        };
        self.known.insert((one, depth), agrees);
        agrees
    }

    /// Whether some path of `node` ends at a position of the read path.
    fn reached(&mut self, node: PlaceId) -> bool {
        (0..=self.read.len()).any(|depth| self.some(node, depth))
    }

    /// Whether some path of `node` agrees with the read path up to its end
    /// and goes on below it, or up to a step that may share storage with the
    /// read path's and after which no step separates them.
    fn past(&mut self, node: PlaceId) -> bool {
        self.graph
            .arms(node)
            .into_iter()
            .any(|one| self.past_one(one))
    }

    fn past_one(&mut self, one: PlaceId) -> bool {
        if let Some(passed) = self.passed.get(&one) {
            return *passed;
        }
        #[cfg(test)]
        place_graph::counted::add(1, 0);
        let passed = match (self.graph.last(one), self.tails) {
            (None, _) => false,
            (Some((parent, Step::Tail(_))), Some(tails)) => {
                self.past(parent) || (tails.below && self.reached(parent))
            }
            (Some((parent, step)), _) => {
                self.past(parent)
                    || self.some(parent, self.read.len())
                    || (0..self.read.len()).any(|depth| {
                        matches!(
                            value_pair(self.read[depth], step),
                            Pair::MayOverlap | Pair::IfThenStop(_) | Pair::Contains
                        ) && self.some(parent, depth)
                    })
            }
        };
        self.passed.insert(one, passed);
        passed
    }
}
