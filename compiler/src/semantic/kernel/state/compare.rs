//! The one path comparison [OWN-7, WIN-2] the write, call, storage-row and
//! loop-header rules read: how a read path stands to a written one, with the
//! conditions under which they meet instead of a proof.
//!
//! Where the active judgment (`places::places_overlap`) separates two steps
//! only by a proved answer, this comparison gives the negation of that
//! answer as a condition and leaves it to the derivation; where the active
//! judgment separates them without one, it answers disjoint; every pair its
//! table does not list may overlap. A condition relates integers only: two
//! map keys of different classes, or a key beside another step, may overlap
//! with no condition, since two key sets can hold one key at different
//! positions. The unknown steps of a loop-carried reference are one place where
//! both paths take the same ones [REF-1]; beside any other step they may
//! overlap. A range's `len` is the difference of the endpoints its
//! formation captured [REF-4], immutable values [OWN-7], so no storage holds
//! it and no write reaches it.

use super::values::{Condition, Step, ValueId};
use crate::semantic::model::CheckedMeasure;
use crate::semantic::places::{WindowPart, parts_overlap};

/// How much this thread compared, which tests hold to the size of the places
/// they compare.
#[cfg(test)]
pub(crate) mod counted {
    use std::cell::Cell;

    /// The pairs of places compared, and the problems the derivation was
    /// posed on whether two places meet.
    #[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
    pub(crate) struct Work {
        pub(crate) pairs: usize,
        pub(crate) problems: usize,
    }

    thread_local! {
        static WORK: Cell<Work> = const { Cell::new(Work { pairs: 0, problems: 0 }) };
    }

    pub(crate) fn add(pairs: usize, problems: usize) {
        WORK.with(|work| {
            let Work { pairs: one, problems: other } = work.get();
            work.set(Work {
                pairs: one + pairs,
                problems: other + problems,
            });
        });
    }

    /// The work since it was last taken.
    pub(crate) fn take() -> Work {
        WORK.with(Cell::take)
    }
}

/// How a read path stands to a written path.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Overlap {
    /// No storage of the read path is written.
    Disjoint,
    /// The read path may overlap the written one, and nothing says where.
    Possible,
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
    walk(read, written, &|_| true).0
}

/// One condition under which two paths meet, with the path its first operand
/// group comes from: the left operand of `Equal`, `Less` and `RangesMeet`,
/// the index of `Within` and `AtOrPast`, and the run of `RangePast`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Sided {
    pub(crate) condition: Condition,
    pub(crate) read_first: bool,
}

/// How two paths stand where a value both name may stand for a different
/// value in each [PAR-2].
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum SidedOverlap {
    Disjoint,
    /// They may overlap, and nothing says where.
    Possible,
    /// Where every condition holds they meet; elsewhere they are disjoint.
    /// A meeting is certain where they share storage there, and otherwise
    /// they only may.
    Meet { conditions: Vec<Sided>, certain: bool },
}

/// [`compare`] for two paths whose values are read apart: a subscript both
/// name is one value in both only where `same` says so, and otherwise a
/// condition on its two values.
pub(crate) fn compare_sides(read: &[Step], written: &[Step], same: &dyn Fn(ValueId) -> bool) -> SidedOverlap {
    let (overlap, sides) = walk(read, written, same);
    match overlap {
        Overlap::Disjoint => SidedOverlap::Disjoint,
        Overlap::Possible => SidedOverlap::Possible,
        Overlap::Meet { conditions, .. } => {
            let certain = !sides.last().is_some_and(|(_, may)| *may);
            SidedOverlap::Meet {
                conditions: conditions
                    .into_iter()
                    .zip(sides)
                    .map(|(condition, (read_first, _))| Sided { condition, read_first })
                    .collect(),
                certain,
            }
        }
    }
}

/// The comparison, with each condition's orientation and whether it was
/// followed by a pair that only may overlap.
fn walk(read: &[Step], written: &[Step], same: &dyn Fn(ValueId) -> bool) -> (Overlap, Vec<(bool, bool)>) {
    if range_length(read) || range_length(written) {
        return (Overlap::Disjoint, Vec::new());
    }
    let mut conditions = Vec::new();
    let mut sides = Vec::new();
    for (read_step, written_step) in read.iter().zip(written) {
        let (answer, read_first) = pair(*read_step, *written_step, same);
        match answer {
            Pair::Same => {}
            Pair::Disjoint => return (Overlap::Disjoint, sides),
            Pair::If(condition) => {
                conditions.push(condition);
                sides.push((read_first, false));
            }
            Pair::IfThenStop(condition) => {
                conditions.push(condition);
                sides.push((read_first, false));
                return (
                    Overlap::Meet {
                        conditions,
                        meet: Meet::Stop,
                    },
                    sides,
                );
            }
            Pair::MayOverlap => {
                if let Some(last) = sides.last_mut() {
                    last.1 = true;
                }
                return if conditions.is_empty() {
                    (Overlap::Possible, sides)
                } else {
                    (
                        Overlap::Meet {
                            conditions,
                            meet: Meet::Stop,
                        },
                        sides,
                    )
                };
            }
            Pair::Contains => {
                return (
                    Overlap::Meet {
                        conditions,
                        meet: Meet::Prefix,
                    },
                    sides,
                );
            }
        }
    }
    let meet = match read.len().cmp(&written.len()) {
        std::cmp::Ordering::Equal => Meet::Equal,
        std::cmp::Ordering::Greater => Meet::Below(written.len()),
        std::cmp::Ordering::Less => Meet::Prefix,
    };
    (Overlap::Meet { conditions, meet }, sides)
}

/// Whether `path` reads the `len` of a range, which is no storage [REF-4].
const fn range_length(path: &[Step]) -> bool {
    matches!(path, [.., Step::Range { .. }, Step::Measure(CheckedMeasure::Length)])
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
        (Step::Page(left), Step::Page(right))
        | (Step::Key(left), Step::Key(right))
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
            if left_start == right_start && left_end == right_end && same(left_start) && same(left_end) {
                Pair::Same
            } else {
                Pair::IfThenStop(Condition::RangesMeet {
                    left: (left_start, left_end),
                    right: (right_start, right_end),
                })
            }
        }
        (Step::Range { start, end }, Step::Index(index)) => {
            return (Pair::IfThenStop(Condition::Within { index, start, end }), false);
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
        ) => return (Pair::IfThenStop(Condition::AtOrPast { index, length }), false),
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
        ) => return (Pair::IfThenStop(Condition::RangePast { start, end, length }), false),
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
            Step::Index(_) | Step::Page(_) | Step::Range { .. } | Step::Part { .. },
        )
        | (
            Step::Index(_) | Step::Page(_) | Step::Range { .. } | Step::Part { .. },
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
