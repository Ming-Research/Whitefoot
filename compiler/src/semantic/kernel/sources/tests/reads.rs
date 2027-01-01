//! [REL-3, REL-4] the bounds of the subscripts a relation reads, at a
//! function's entry and where a loop's inputs owe an invariant.

use super::super::super::derive::{Outcome, Shortcuts};
use super::super::derivation::{Derivation, Judged, One};
use super::super::obligations::{self, OwnKind, RecordKind};
use super::super::own::OwnSlot;
use super::super::{Goal, Slot, Unsupported};
use super::{TypeRanges, proved, with_sources_of};
use crate::semantic::kernel::relation::Relation;
use crate::semantic::kernel::state::values::ValueId;
use crate::semantic::kernel::state::{Point, State, StateFailure};

/// Each subscript a function's requirement writes has a goal at its entry:
/// one through a page selector, and one whose read the relation's two sides
/// cancel. A call owes the requirements and none of them again.
#[test]
fn an_entry_owes_the_bound_of_every_subscript_its_requirements_write() {
    let parameters = "rows: &Array<Slots<u8, 8>, 4>, pages: &Paged<u64>, i: u64";
    let requirements = |limit: &str| {
        format!(
            "  requires i < {limit};\n  requires rows^[i].len <= rows^[i].len;\n  requires 2_u64 <= pages^.pages.len;\n  requires 0_u64 < pages^.pages[1_u64].len;\n"
        )
    };
    let items = format!(
        "fn need({parameters}) -> r: unit pure contract {{\n{}}} {{\n  return unit;\n}}\n\nfn ask({parameters}) -> r: unit pure contract {{\n{}}} {{\n  need(rows: rows, pages: pages, i: i);\n  return unit;\n}}\n",
        requirements("4_u64"),
        requirements("4_u64"),
    );
    with_sources_of(
        &items,
        "need",
        &mut One::new(Shortcuts::On),
        |_, _, sources| {
            assert!(sources.unformed.is_empty(), "{:?}", sources.unformed);
            assert!(sources.unanswered.is_empty(), "{:?}", sources.unanswered);
            let slots = sources.own.records.iter().zip(&sources.own_answers);
            let reads = slots
                .filter(|(record, _)| record.kind == OwnKind::RequirementReads)
                .map(|(_, slot)| slot)
                .collect::<Vec<_>>();
            assert_eq!(
                reads.len(),
                3,
                "both sides' `rows^[i]` and the page: {reads:?}"
            );
            assert!(
            reads.iter().all(|slot| matches!(slot, OwnSlot::Judged(own_goal) if own_goal.answer.outcome == Outcome::Proved)),
            "{reads:?}"
        );
        },
    );
    with_sources_of(
        &items,
        "ask",
        &mut One::new(Shortcuts::On),
        |_, _, sources| {
            assert!(sources.unformed.is_empty(), "{:?}", sources.unformed);
            assert!(sources.unanswered.is_empty(), "{:?}", sources.unanswered);
            let own = sources
                .own
                .records
                .iter()
                .map(|record| record.kind)
                .collect::<Vec<_>>();
            assert_eq!(
                own,
                [OwnKind::RequirementReads; 3],
                "its own requirements' reads"
            );
        },
    );
}

/// A derivation that declines every goal under facts of its own: a
/// counted loop's next input has the binder's successor.
struct Declining {
    ranges: TypeRanges,
}

impl Derivation for Declining {
    fn interval(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        value: ValueId,
    ) -> Result<Option<(i128, i128)>, StateFailure> {
        self.ranges.interval(state, point, value)
    }

    fn judge(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        goal: &Goal,
    ) -> Result<Option<Judged>, StateFailure> {
        if !goal.assuming.is_empty() {
            return Ok(None);
        }
        self.ranges.judge(state, point, goal)
    }

    fn contradictory_with_no_case(
        &mut self,
        state: &mut State<'_>,
        point: Point,
    ) -> Result<bool, StateFailure> {
        self.ranges.contradictory_with_no_case(state, point)
    }

    fn contradictory(&mut self, state: &mut State<'_>, point: Point) -> Result<bool, StateFailure> {
        self.ranges.contradictory(state, point)
    }

    fn basis(
        &mut self,
        state: &mut State<'_>,
        point: Point,
        relation: &Relation<ValueId>,
    ) -> Result<bool, StateFailure> {
        self.ranges.basis(state, point, relation)
    }
}

/// [STATE-5] an invariant judged at its base input and not at the next one
/// is listed as unanswered: the base's proof says nothing of the next.
#[test]
fn an_invariant_with_an_input_not_judged_is_unanswered() {
    let items = "fn turn() -> r: u64 pure {\n  let n = 0_u64;\n  for (\n    i in 0_u64..4_u64,\n    invariant few: n <= 9_u64\n  ) {\n    set n = 1_u64;\n  }\n  return n;\n}\n";
    let mut declining = Declining { ranges: proved() };
    with_sources_of(items, "turn", &mut declining, |kept, _, sources| {
        let record = kept
            .function
            .obligations
            .iter()
            .position(|record| {
                obligations::kind(&kept.function, record) == RecordKind::HeaderInvariant
            })
            .expect("the invariant has a record");
        assert!(
            matches!(&sources.answers[record], Slot::Inputs(inputs) if inputs.len() == 1),
            "{:?}",
            sources.answers[record]
        );
        let record = u32::try_from(record).expect("a record number");
        assert_eq!(sources.unanswered, [(record, Unsupported::RangeClause)]);
    });
}
