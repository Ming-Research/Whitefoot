//! [DIAG-2, INV-2] corners of a carried obligation's identity: two formations
//! in one statement, a type whose range and plain invariants alternate, a
//! result list that holds one type directly and below two payloads of one
//! variant, and a function that calls itself. The reference is DIAG-2: the
//! node, the position, the path and the invariant's place among all those its
//! type declares.

use std::collections::BTreeSet;

use super::super::{Scripted, forms_of, kept, with_sources_of};
use super::{LEAVES, records_of};
use crate::semantic::kernel::derive::Outcome;
use crate::semantic::kernel::sources::Sources;
use crate::semantic::kernel::sources::audit::audit;
use crate::semantic::kernel::sources::obligations::{ObligationKey, RecordKind};
use crate::semantic::kernel::state::recording::KeptForm;

/// The keys of the carried obligations of `kinds`, a record's and a goal's no
/// record owes alike, each once.
fn keys_of(kept: &KeptForm, sources: &Sources, kinds: &[RecordKind]) -> Vec<ObligationKey> {
    let records = kinds
        .iter()
        .flat_map(|kind| records_of(kept, *kind))
        .map(|record| sources.keys[record as usize].clone());
    let carried = sources
        .own_goals()
        .filter_map(|goal| goal.carried.as_ref())
        .map(|carried| carried.key.clone());
    let mut keys: Vec<ObligationKey> = Vec::new();
    for key in records.chain(carried) {
        if !keys.contains(&key) {
            keys.push(key);
        }
    }
    keys
}

fn spelled(keys: &[ObligationKey]) -> BTreeSet<(String, u32)> {
    keys.iter().map(|key| (key.role.clone(), key.n)).collect()
}

/// Checks that the audit of `name` finds no defect, a shared KEY among them.
fn audited(items: &str, name: &str) {
    let forms = forms_of(items, &[name]);
    let form = kept(&forms, name);
    let mut state = form.state().expect("the state forms");
    let sources = form
        .sources(&mut state, &mut Scripted::all(Outcome::Proved))
        .expect("the sources form");
    let defects = audit(&mut state, &form.function, &sources)
        .expect("the audit runs")
        .defects;
    assert_eq!(defects, Vec::<String>::new());
}

/// Two formations of one type written in one statement are two nodes, so what
/// each owes, its own invariant's record and its part's goal, has a key of its
/// own.
#[test]
fn two_formations_in_one_statement_have_keys_of_their_own() {
    let items = format!(
        "{LEAVES}fn twice(leaf: Leaf) -> (first: Mid, second: Mid) pure {{\n  return Mid(pad: 1_u64, leaf: leaf), Mid(pad: 2_u64, leaf: leaf);\n}}\n"
    );
    with_sources_of(
        &items,
        "twice",
        &mut Scripted::all(Outcome::Proved),
        |kept, _, sources| {
            let keys = keys_of(kept, sources, &[RecordKind::Construction])
                .into_iter()
                .filter(|key| key.role.starts_with("carried-formation:"))
                .collect::<Vec<_>>();
            let nodes = keys
                .iter()
                .map(|key| key.node.clone())
                .collect::<BTreeSet<_>>();
            assert_eq!((keys.len(), nodes.len()), (4, 2), "{keys:?}");
            for node in nodes {
                let own = keys
                    .iter()
                    .filter(|key| key.node == node)
                    .cloned()
                    .collect::<Vec<_>>();
                let expected = [
                    ("carried-formation:-".to_owned(), 0),
                    ("carried-formation:f1".to_owned(), 0),
                ];
                assert_eq!(spelled(&own), BTreeSet::from(expected));
            }
        },
    );
    audited(&items, "twice");
}

/// The declaration ordinal counts every invariant of the type: a plain one
/// written after a range one is the type's second, though the checker records
/// the plain ones alone.
#[test]
fn a_plain_invariant_after_a_range_one_keeps_its_place() {
    let items = "struct Mixed {\n  v: u64;\n  cells: Array<u64, 4>;\n  invariant(m): forall low(k in 0_u64..m^.cells.len): m^.cells[k] <= 9_u64;\n  invariant small(m): m.v <= 9_u64;\n}\n\nstruct Holder {\n  mixed: Mixed;\n}\n\nfn need(mixed: Mixed, holder: Holder) -> r: unit pure {\n  return unit;\n}\n\nfn caller(mixed: Mixed, holder: Holder) -> r: unit pure {\n  need(mixed: mixed, holder: holder);\n  return unit;\n}\n";
    with_sources_of(
        items,
        "caller",
        &mut Scripted::all(Outcome::Proved),
        |kept, _, sources| {
            let keys = keys_of(kept, sources, &[RecordKind::CarriedRequirement]);
            let own = "carried-requires:need:0:-".to_owned();
            let part = "carried-requires:need:1:f0".to_owned();
            assert_eq!(
                spelled(&keys),
                BTreeSet::from([(own.clone(), 0), (own, 1), (part.clone(), 0), (part, 1)])
            );
        },
    );
    audited(items, "caller");
}

/// Of a result list that holds one type directly, and twice in one variant of
/// an enum, each obligation is told apart by its result and its path.
#[test]
fn a_result_lists_obligations_differ_by_result_and_payload_field() {
    let items = format!(
        "{LEAVES}enum Duo {{\n  Neither();\n  Both(one: Leaf, two: Leaf);\n}}\n\nfn split(a: Leaf, b: Leaf, duo: Duo) -> (first: Leaf, second: Leaf, rest: Duo) pure {{\n  return a, b, duo;\n}}\n"
    );
    with_sources_of(
        &items,
        "split",
        &mut Scripted::all(Outcome::Proved),
        |kept, _, sources| {
            let keys = keys_of(kept, sources, &[RecordKind::CarriedPostcondition]);
            let role =
                |result: u32, path: &str| (format!("carried-ensures:result:{result}:{path}"), 0);
            assert_eq!(
                spelled(&keys),
                BTreeSet::from([role(0, "-"), role(1, "-"), role(2, "v1.0"), role(2, "v1.1")])
            );
            let nodes = keys
                .iter()
                .map(|key| key.node.clone())
                .collect::<BTreeSet<_>>();
            assert_eq!(nodes.len(), 3, "each result's own node: {keys:?}");
        },
    );
    audited(&items, "split");
}

/// A function that calls itself with a value it forms owes the callee's
/// parameter at the call and the formed value at the formation, though both
/// records name the function itself.
#[test]
fn a_call_of_itself_and_a_formation_are_two_obligations() {
    let items = format!(
        "{LEAVES}fn again(leaf: Leaf, n: u64) -> r: u64 pure {{\n  if n == 0_u64 {{\n    return leaf.v;\n  }}\n  let next = Leaf(v: 1_u64);\n  let less = n -wrap 1_u64;\n  let got = again(leaf: next, n: less);\n  return got;\n}}\n"
    );
    with_sources_of(
        &items,
        "again",
        &mut Scripted::all(Outcome::Proved),
        |kept, _, sources| {
            let keys = keys_of(
                kept,
                sources,
                &[RecordKind::CarriedRequirement, RecordKind::Construction],
            );
            assert_eq!(
                spelled(&keys),
                BTreeSet::from([
                    ("carried-requires:again:0:-".to_owned(), 0),
                    ("carried-formation:-".to_owned(), 0)
                ])
            );
            assert_ne!(keys[0].node, keys[1].node);
        },
    );
    audited(&items, "again");
}
