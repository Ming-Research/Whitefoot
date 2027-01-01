//! [REL-3, INV-2] every position that owes a type's invariants, by every kind
//! of path below the value there. The reference is the listing written here
//! from the rules, not the checker's own enumeration: REL-3's positions, and
//! INV-2's paths by length and then in declaration order.

use super::super::{Scripted, forms_of, kept, with_sources_of};
use super::{LEAVES, RESET, records_of};
use crate::semantic::kernel::derive::{Outcome, Shortcuts};
use crate::semantic::kernel::sources::Sources;
use crate::semantic::kernel::sources::derivation::One;
use crate::semantic::kernel::sources::obligations::RecordKind;
use crate::semantic::kernel::sources::own::OwnSlot;
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::obligations::ObligationSubject;

/// A value with an invariant of its own and one below a field, a subscript, a
/// payload and a `Box`'s content, a field no invariant reads, and a function
/// for each position.
const EACH: &str = "enum Maybe {
  Nothing();
  Just(leaf: Leaf);
}

struct Each {
  own: u64;
  spare: u64;
  part: Leaf;
  row: Array<Leaf, 2>;
  maybe: Maybe;
  boxed: Box<Leaf>;
  invariant whole(each): each.own <= 3_u64;
}

fn need(each: &Each) -> r: u64 reads(each.own) {
  return each^.own;
}

fn argument(each: &Each) -> r: u64 reads(each) {
  let got = need(each: each);
  return got;
}

fn result(each: Each) -> made: Each pure {
  return move each;
}

fn referent(each: &Each) -> r: unit writes(each.spare) {
  set each^.spare = 99_u64;
  return unit;
}

fn formation(part: Leaf, row: Array<Leaf, 2>, maybe: Maybe, boxed: Box<Leaf>) -> made: Each pure {
  let made = Each(own: 0_u64, spare: 0_u64, part: part, row: row, maybe: maybe, boxed: move boxed);
  return move made;
}

fn atomic_end(each: Shared<Each>) -> r: u64 pure waits {
  atomic e = &each {
    set e^.spare = 99_u64;
  }
  return 0_u64;
}
";

/// INV-2's paths of `Each`, as a key spells them.
const PATHS: [&str; 5] = ["-", "f2", "f3/i", "f4/v1.0", "f5/f0"];

/// Each position with its function and what a key's role there starts with.
const POSITIONS: [(&str, &str); 5] = [
    ("argument", "carried-requires:need:0"),
    ("result", "carried-ensures:result:0"),
    ("referent", "carried-ensures:parameter:0"),
    ("formation", "carried-formation"),
    ("atomic_end", "carried-atomic:0"),
];

/// The roles of the goals of `sources` at the position `role` names.
fn owed(sources: &Sources, role: &str) -> Vec<String> {
    sources
        .own_goals()
        .filter_map(|goal| goal.carried.as_ref())
        .map(|carried| carried.key.role.clone())
        .filter(|found| found.starts_with(role))
        .collect()
}

/// Each position owes the invariant of each path once, in INV-2's order. The
/// control drops each goal in turn, and the comparison fails.
#[test]
fn every_position_owes_the_invariant_of_every_path() {
    let items = format!("{LEAVES}{EACH}");
    for (function, role) in POSITIONS {
        let forms = forms_of(&items, &[function]);
        let form = kept(&forms, function);
        let mut state = form.state().expect("the state forms");
        let mut sources = form
            .sources(&mut state, &mut Scripted::all(Outcome::Proved))
            .expect("the sources form");
        assert_eq!(
            sources.unformed,
            [],
            "{function}: every obligation has a goal"
        );
        let listed = PATHS.map(|path| format!("{role}:{path}"));
        assert_eq!(owed(&sources, role), listed, "{function}");
        for dropped in 0..sources.own_answers.len() {
            let answer = std::mem::take(&mut sources.own_answers[dropped]);
            let OwnSlot::Judged(goal) = &answer else {
                panic!("{function}: the record {dropped} is judged: {answer:?}");
            };
            let here = goal
                .carried
                .as_ref()
                .is_some_and(|carried| carried.key.role.starts_with(role));
            assert_eq!(
                owed(&sources, role) != listed,
                here,
                "{function} without goal {dropped}"
            );
            sources.own_answers[dropped] = answer;
        }
    }
}

/// [STATE-3] a write to a field beside every path changes nothing an invariant
/// reads: what the exit and the atomic block's end owe is listed and derived
/// from what held before the write.
#[test]
fn a_write_beside_every_path_leaves_each_obligation_derived() {
    let items = format!("{LEAVES}{EACH}");
    for (function, role) in [POSITIONS[2], POSITIONS[4]] {
        with_sources_of(
            &items,
            function,
            &mut One::new(Shortcuts::On),
            |_, _, sources| {
                assert_eq!(owed(sources, role).len(), PATHS.len(), "{function}");
                for goal in sources.own_goals() {
                    assert_eq!(
                        goal.answer.outcome,
                        Outcome::Proved,
                        "{function}: {:?}",
                        goal.carried
                    );
                }
            },
        );
    }
}

/// [DIAG-2] a record whose identity no member of its site has is listed as a
/// defect, which stops the compile, and takes no other member's answer.
#[test]
fn a_record_of_no_owed_identity_is_listed_and_not_answered() {
    let mut forms = forms_of(RESET, &["reset"]);
    let form = forms
        .iter_mut()
        .find(|form| form.function.name == "reset")
        .expect("reset is kept");
    let records = records_of(form, RecordKind::AtomicExit);
    let [record] = records.as_slice() else {
        panic!("one record of the state's invariant: {records:?}");
    };
    let unmatched = |form: &KeptForm| {
        let mut state = form.state().expect("the state forms");
        let sources = form
            .sources(&mut state, &mut Scripted::all(Outcome::Proved))
            .expect("the sources form");
        (
            sources.unmatched.clone(),
            owed(&sources, "carried-atomic:0"),
        )
    };
    let owes = vec!["carried-atomic:0:-".to_owned()];
    assert_eq!(unmatched(form), (Vec::new(), owes.clone()));
    let ObligationSubject::AtomicExit { target, .. } =
        &mut form.function.obligations[*record as usize].subject
    else {
        panic!("an atomic exit's record");
    };
    *target = 1;
    assert_eq!(unmatched(form), (vec![*record], owes));
}
