//! [EFF-5, OP-11, REF-2] the audit of the answers to the judgments of
//! places, and how the work of a judgment grows with the joins its
//! references pass.

use std::fmt::Write;

use super::super::super::derive::{Outcome, Shortcuts};
use super::super::audit::audit;
use super::super::obligations::{self, RecordKind};
use super::super::{Slot, Sources, Unsupported, separations};
use super::{KeptForm, forms_of, kept};
use crate::semantic::kernel::tallies::{Counting, Tally};
use crate::semantic::model::{
    BindingId, CheckedCallAccess, CheckedReferenceHolder, CheckedSeparationJudgment,
};

const CELLS: &str = "struct Cell {
  value: u64;
}

fn put(first: &u64, second: &u64) -> result: unit writes(first), writes(second) {
  set first^ = 1_u64;
  set second^ = 2_u64;
  return unit;
}

fn probe(cells: &Array<Cell, 4>, i: u64, j: u64) -> result: u64 writes(cells) contract {
  requires i < 4_u64;
  requires j < 4_u64;
  requires i != j;
} {
  put(first: &cells^[i].value, second: &cells^[j].value);
  let kept = &cells^[i].value;
  set cells^[j] = Cell(value: 0_u64);
  return kept^;
}
";

/// [STATE-4] the audit reports a question about places left with no answer
/// and no reason, and a judgment no record of the function stands behind,
/// which would leave it unreported.
#[test]
fn the_audit_reports_a_lost_answer_and_an_unrecorded_judgment() {
    let forms = forms_of(CELLS, &["probe"]);
    let form = kept(&forms, "probe");
    let mut state = form.state().expect("the state forms");
    let (sources, _) = form
        .judged(&mut state, Shortcuts::On)
        .expect("the sources are judged");
    let whole = audit(&mut state, &form.function, &sources).expect("the audit runs");
    assert!(
        whole.defects.is_empty() && whole.separations >= 2,
        "{whole:?}"
    );

    for wanted in [
        RecordKind::CallSeparation,
        RecordKind::ReferencePreservation,
    ] {
        let (index, record) = form
            .function
            .obligations
            .iter()
            .enumerate()
            .find(|(_, record)| obligations::kind(&form.function, record) == wanted)
            .expect("a record of the kind");
        let mut lost = sources.clone();
        lost.answers[index] = Slot::Unanswered;
        let defects = audit(&mut state, &form.function, &lost)
            .expect("the audit runs")
            .defects;
        assert_eq!(
            defects,
            [format!(
                "record {index} of kind {wanted:?} is not answered: None"
            )],
        );

        let judgments = separations::judgments(&form.function, record)
            .expect("a question about places")
            .to_vec();
        let mut unrecorded = form.function.clone();
        for question in &mut unrecorded.call_separations {
            question
                .judgments
                .retain(|judgment| !judgments.contains(judgment));
        }
        assert_eq!(separations::unrecorded(&unrecorded), judgments);
        let defects = audit(&mut state, &unrecorded, &sources)
            .expect("the audit runs")
            .defects;
        assert_eq!(defects.len(), judgments.len(), "{defects:?}");
        assert!(
            defects
                .iter()
                .all(|defect| defect.ends_with("has no record")),
            "{defects:?}"
        );
    }
}

/// [EFF-5, REF-2] a judgment the walk reaches that compares a place the state does not name is
/// listed as such at its site, and is neither proved nor open: the specification's verdict stops
/// there.
#[test]
fn a_judgment_of_a_place_the_state_does_not_name_is_listed_as_unresolved() {
    let forms = forms_of(CELLS, &["probe"]);
    let whole = kept(&forms, "probe");
    let judged = |form: &KeptForm| {
        let mut state = form.state().expect("the state forms");
        form.judged(&mut state, Shortcuts::On)
            .expect("the sources are judged")
            .0
    };
    let unresolved = |sources: &Sources| {
        sources.unanswered.iter().find_map(|(_, why)| match why {
            Unsupported::UnresolvedPlace(site) => Some(site.clone()),
            _ => None,
        })
    };
    assert_eq!(unresolved(&judged(whole)), None);

    for (number, separation) in whole.function.separations.iter().enumerate() {
        let mut unnamed = whole.clone();
        match &mut unnamed.function.separations[number].judgment {
            CheckedSeparationJudgment::Call { left, .. } => {
                *left = CheckedCallAccess::Below {
                    argument: 0,
                    steps: None,
                };
            }
            CheckedSeparationJudgment::Named { read, .. } => {
                *read = CheckedCallAccess::Below {
                    argument: 0,
                    steps: None,
                };
            }
            CheckedSeparationJudgment::Preserved { holder, .. } => {
                *holder = CheckedReferenceHolder::Variable(BindingId(u32::MAX));
            }
        }
        let sources = judged(&unnamed);
        assert_eq!(unresolved(&sources).as_ref(), Some(&separation.site));
        for (record, slot) in unnamed.function.obligations.iter().zip(&sources.answers) {
            let asked =
                separations::judgments(&unnamed.function, record).is_some_and(|judgments| {
                    judgments
                        .iter()
                        .any(|judgment| *judgment as usize == number)
                });
            assert!(!asked || matches!(slot, Slot::Unanswered), "{slot:?}");
        }
    }
}

/// What the work of one judgment comes to over a number of levels.
#[derive(Clone, Copy, Debug)]
struct Counted {
    pairs: usize,
    problems: usize,
    judgments: usize,
}

/// One kind of judgment: the leaf of the nested places, what is declared
/// beside `probe`, and `probe`'s last statements, where `CHOSEN` is a
/// reference a join at every level formed and `OTHER` the path of a place
/// apart from each it may name.
///
/// The statements read no value through `CHOSEN` where they can do without: a
/// value read there is one for each path, and what a proof over such values
/// costs is no work of a judgment.
struct Growing {
    name: &'static str,
    leaf: &'static str,
    beside: &'static str,
    parameters: &'static str,
    row: &'static str,
    last: &'static str,
}

impl Growing {
    /// The program whose reference passes `levels` joins of two elements,
    /// each apart from the other place at the last level.
    fn items(&self, levels: usize) -> String {
        let mut items = format!("nocopy struct L0 {{\n  {}\n}}\n\n", self.leaf);
        for level in 1..=levels {
            let _ = write!(
                items,
                "nocopy struct L{level} {{\n  items: Array<L{}, 3>;\n}}\n\n",
                level - 1
            );
        }
        if !self.beside.is_empty() {
            let _ = writeln!(items, "{}", self.beside);
        }
        let _ = write!(
            items,
            "fn probe({}root: &L{levels}, flag: Bool",
            self.parameters
        );
        let names = |level| ["x", "y", "z"].map(|name| format!("{name}{level}"));
        for name in (1..=levels).flat_map(names) {
            let _ = write!(items, ", {name}: u64");
        }
        let _ = writeln!(
            items,
            ") -> result: u64 {}writes(root) contract {{",
            self.row
        );
        for name in (1..=levels).flat_map(names) {
            let _ = writeln!(items, "  requires {name} < 3_u64;");
        }
        let _ = write!(
            items,
            "  requires x{levels} != z{levels};\n  requires y{levels} != z{levels};\n}} {{\n"
        );
        let (mut above, mut other) = ("root".to_owned(), "root^".to_owned());
        for level in 1..=levels {
            let _ = write!(
                items,
                "  let p{level} = &{above}^.items[x{level}];\n  let q{level} = &{above}^.items[y{level}];\n  if flag {{\n    set p{level} = q{level};\n  }}\n"
            );
            above = format!("p{level}");
            let _ = write!(other, ".items[z{level}]");
        }
        items.push_str(&self.last.replace("CHOSEN", &above).replace("OTHER", &other));
        items.push_str("}\n");
        items
    }

    /// The work of judging the program of `levels`, every question about
    /// places of which is proved.
    fn counted(&self, levels: usize) -> Counted {
        let items = self.items(levels);
        let forms = forms_of(&items, &["probe"]);
        let form = kept(&forms, "probe");
        let mut state = form.state().expect("the state forms");
        let counting = Counting::start();
        let (sources, _) = form
            .judged(&mut state, Shortcuts::On)
            .expect("the sources are judged");
        let (pairs, problems) = (
            counting.of(Tally::PlacePair),
            counting.of(Tally::PlaceProblem),
        );
        let mut questions = 0;
        for (record, slot) in form.function.obligations.iter().zip(&sources.answers) {
            if !obligations::kind(&form.function, record).separation() {
                continue;
            }
            questions += 1;
            assert!(
                matches!(slot, Slot::One(answer) if answer.outcome == Outcome::Proved),
                "{} at {levels} levels: {slot:?}",
                self.name
            );
        }
        assert!(
            questions >= 1 << levels,
            "{}: {questions} pairs of paths at {levels} levels",
            self.name
        );
        Counted {
            pairs: pairs as usize,
            problems: problems as usize,
            judgments: form.function.separations.len(),
        }
    }
}

/// [OWN-7] the pairs of places a judgment meets and the conditions it poses
/// grow with the joins a reference passes, and not with its paths, which
/// double at each join; the judgments grow with the events and the
/// references held at them. Each of `levels` is two more than the one before.
fn grows_with_the_joins(growing: &Growing, levels: &[usize]) {
    let mut before: Option<Counted> = None;
    for levels in levels.iter().copied() {
        let counted = growing.counted(levels);
        eprintln!("{} at {levels} levels: {counted:?}", growing.name);
        if let Some(fewer) = before {
            let within = |fewer: usize, more: usize| fewer > 0 && 2 * more <= 5 * fewer;
            assert!(
                within(fewer.pairs, counted.pairs)
                    && within(fewer.problems, counted.problems)
                    && within(fewer.judgments, counted.judgments),
                "{} at {levels} levels: {counted:?} after {fewer:?} at two fewer",
                growing.name
            );
        }
        before = Some(counted);
    }
}

#[test]
fn two_arguments_of_a_call_are_judged_with_work_that_grows_with_the_joins() {
    let growing = Growing {
        name: "two arguments of a call [EFF-5]",
        leaf: "value: u64;",
        beside: "fn put(first: &L0, second: &L0) -> result: unit writes(first), writes(second) {\n  set first^.value = 1_u64;\n  set second^.value = 2_u64;\n  return unit;\n}\n",
        parameters: "",
        row: "",
        last: "  put(first: CHOSEN, second: &OTHER);\n  return 0_u64;\n",
    };
    grows_with_the_joins(&growing, &[4, 6, 8]);
}

#[test]
fn a_reference_after_a_write_is_judged_with_work_that_grows_with_the_joins() {
    let growing = Growing {
        name: "a reference after a write [REF-2]",
        leaf: "value: u64;",
        beside: "",
        parameters: "",
        row: "",
        last: "  let kept = &CHOSEN^.value;\n  set OTHER = L0(value: 0_u64);\n  let again = &kept^;\n  return 0_u64;\n",
    };
    grows_with_the_joins(&growing, &[4, 6, 8]);
}

#[test]
fn an_exchange_is_judged_with_work_that_grows_with_the_joins() {
    let growing = Growing {
        name: "the places of an exchange [OP-11]",
        leaf: "value: u64;\n  next: Option<Box<L0>>;",
        beside: "",
        parameters: "",
        row: "",
        last: "  let parent = &OTHER;\n  match parent^.next {\n    Some(value: child) => {\n      swap(first: CHOSEN, second: &child^.inner);\n    }\n    None() => {\n    }\n  }\n  return 0_u64;\n",
    };
    grows_with_the_joins(&growing, &[4, 6, 8]);
}

#[test]
fn entries_after_a_write_of_a_key_set_are_judged_with_work_that_grows_with_the_joins() {
    // The formation states the length it reads through the reference.
    let growing = Growing {
        name: "entries after a write of a key set [REF-2, SHARE-2]",
        leaf: "keys: KeySet;",
        beside: "const names: Array<u8, 2> =[97_u8, 98_u8];\n",
        parameters: "m: &ConcurrentHashMap<u8>, ",
        row: "reads(m), ",
        last: "  let entries = &m^[CHOSEN^.keys];\n  key_set_insert(keys: &OTHER.keys, key: &names[0_u64..1_u64]);\n  return entries^.len;\n",
    };
    grows_with_the_joins(&growing, &[2, 4]);
}

#[test]
fn a_page_after_a_call_on_another_window_is_judged_with_work_that_grows_with_the_joins() {
    // The page's bound is a length read through the reference.
    let growing = Growing {
        name: "a page after a call that shortens another window [REF-2, OP-10]",
        leaf: "window: Box<Paged<u64>>;",
        beside: "fn drop_last(window: &Paged<u64>) -> result: unit writes(window.last), writes(window.len) contract {\n  requires window^.len > 0_u64;\n} {\n  let old = take_back(window: window);\n  return unit;\n}\n",
        parameters: "",
        row: "",
        last: "  if CHOSEN^.window.inner.pages.len > 0_u64 {\n    if OTHER.window.inner.len > 0_u64 {\n      let page = &CHOSEN^.window.inner.pages[0_u64];\n      drop_last(window: &OTHER.window.inner);\n      let again = &page^[0_u64..0_u64];\n    }\n  }\n  return 0_u64;\n",
    };
    grows_with_the_joins(&growing, &[2, 4]);
}
