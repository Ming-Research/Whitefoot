//! [INV-2] the limit on a type's carried invariants and the set a type within
//! it carries, read from the unit's table: what is counted, what is refused
//! and which item a refusal names, over types whose paths no listing reaches.

use std::sync::Arc;

use super::super::forms_of;
use super::{LEAVES, nominal, subscript};
use crate::semantic::kernel::invariant::limit::{CarriedSet, Excess, Owner, carried};
use crate::semantic::kernel::relation::Step;
use crate::semantic::kernel::state::recording::KeptForm;
use crate::semantic::model::{CheckedNominalKind, CheckedType};

/// `levels` structs, each of two fields of the one before it and the first of
/// two `base`s: the last, `<name><levels>`, holds 2^levels of them over
/// 2 * levels distinct steps.
pub(super) fn fork(name: &str, base: &str, levels: usize) -> String {
    (1..=levels)
        .map(|level| {
            let part = if level == 1 {
                base.to_owned()
            } else {
                format!("{name}{}", level - 1)
            };
            format!("struct {name}{level} {{\n  left: {part};\n  right: {part};\n}}\n\n")
        })
        .collect()
}

/// The form of a function over `items` that takes a reference to a `ty`.
fn form_of(items: &str, ty: &str) -> KeptForm {
    let items =
        format!("{LEAVES}{items}fn hold(value: &{ty}) -> r: unit pure {{\n  return unit;\n}}\n");
    forms_of(&items, &["hold"])
        .into_iter()
        .next()
        .expect("hold's form")
}

fn set_of(form: &KeptForm, ty: CheckedType) -> Arc<CarriedSet> {
    form.contracts.carried(ty, form.types())
}

fn excess(set: &CarriedSet) -> &Excess {
    match set {
        CarriedSet::Over(excess) => excess,
        CarriedSet::Within(carried) => panic!("{} invariants are within the limit", carried.len()),
    }
}

/// The name of the type that declares the item `excess` names, and its path.
fn named(form: &KeptForm, excess: &Excess) -> (String, Vec<Step>) {
    let declaring = form
        .nominals
        .iter()
        .find(|nominal| nominal.id == excess.item.declaring)
        .expect("a declaration");
    (declaring.name.clone(), excess.item.path.clone())
}

/// [INV-2] eight levels of two fields put `Leaf`'s invariant on 256 paths over
/// 16 steps, the most the limit allows, and nine on 512 over 18, more than
/// 288. The refusal names the first item: the left field at each level.
#[test]
fn a_fork_is_within_the_limit_at_eight_levels_and_over_it_at_nine() {
    let form = form_of(&fork("Fork", "Leaf", 9), "Fork9");
    let eight = carried(nominal(&form, "Fork8"), form.types(), &form.contracts);
    assert_eq!(eight.len(), 256, "2^8 paths, each once");
    let distinct = eight
        .iter()
        .map(|item| item.path.clone())
        .collect::<std::collections::HashSet<_>>();
    assert_eq!(distinct.len(), 256, "no path twice");
    let set = set_of(&form, nominal(&form, "Fork9"));
    let excess = excess(&set);
    assert_eq!((excess.ways, excess.allowance()), (18, 288));
    assert_eq!(
        named(&form, excess),
        ("Leaf".to_owned(), vec![Step::Field(0); 9])
    );
}

/// [INV-2] forty levels hold 2^40 paths, which no listing finishes: the type
/// is refused from its 41 types and 80 steps.
#[test]
fn a_type_with_more_paths_than_can_be_listed_is_refused() {
    let form = form_of(&fork("Fork", "Leaf", 40), "Fork40");
    let set = set_of(&form, nominal(&form, "Fork40"));
    let excess = excess(&set);
    assert_eq!((excess.ways, excess.allowance()), (80, 1280));
    assert_eq!(excess.item.path, vec![Step::Field(0); 40]);
}

/// [INV-2] a struct of 300 fields of one type has a path and a step for each,
/// so however wide it is it stays within the limit.
#[test]
fn a_wide_struct_is_within_the_limit() {
    let fields = (0..300)
        .map(|field| format!("  leaf{field}: Leaf;\n"))
        .collect::<String>();
    let form = form_of(&format!("struct Wide {{\n{fields}}}\n\n"), "Wide");
    let found = carried(nominal(&form, "Wide"), form.types(), &form.contracts);
    let paths = found
        .iter()
        .map(|item| item.path.clone())
        .collect::<Vec<_>>();
    assert_eq!(
        paths,
        (0..300)
            .map(|field| vec![Step::Field(field)])
            .collect::<Vec<_>>()
    );
}

/// [INV-2] a refusal names the first item, in the carried set's order, of an
/// invariant over its allowance: of two forks the one whose field is declared
/// first, of two invariants on one path the first declared, and never an
/// invariant within its allowance on a shorter path.
#[test]
fn a_refusal_names_the_first_item_over_its_allowance() {
    let items = format!(
        "struct Lone {{\n  v: u64;\n  invariant small(lone): lone.v <= 9_u64;\n}}\n\nstruct Cap {{\n  v: u64;\n  w: u64;\n  invariant low(cap): cap.v <= 3_u64;\n  invariant high(cap): cap.w <= 5_u64;\n}}\n\n{}{}struct Both {{\n  lone: Lone;\n  caps: Caps9;\n  leaves: Fork9;\n}}\n\nstruct Swapped {{\n  lone: Lone;\n  leaves: Fork9;\n  caps: Caps9;\n}}\n\nstruct Pair {{\n  both: Both;\n  swapped: Swapped;\n}}\n\n",
        fork("Fork", "Leaf", 9),
        fork("Caps", "Cap", 9),
    );
    let form = form_of(&items, "Pair");
    let below = |field: u32| {
        let mut path = vec![Step::Field(field)];
        path.extend(vec![Step::Field(0); 9]);
        path
    };
    for (ty, declaring) in [("Both", "Cap"), ("Swapped", "Leaf")] {
        let set = set_of(&form, nominal(&form, ty));
        let excess = excess(&set);
        assert_eq!(
            named(&form, excess),
            (declaring.to_owned(), below(1)),
            "{ty}"
        );
        assert_eq!(
            excess.item.ordinal, 0,
            "{ty}: the first invariant its type declares"
        );
    }
}

/// [INV-2, TYPE-12] a `Segments`' element is two subscripts below it, so a
/// plain invariant of the element type is lifted with two bound variables, and
/// an element's own range invariant, which would have three, is not carried.
#[test]
fn a_segments_element_is_carried_through_two_subscripts() {
    let items = "struct Strip {\n  cells: Array<u64, 4>;\n  invariant(run): forall low(k in 0_u64..run^.cells.len): run^.cells[k] <= 9_u64;\n}\n\nstruct Rows {\n  leaves: Box<Segments<Leaf>>;\n  strips: Box<Segments<Strip>>;\n}\n\n";
    let form = form_of(items, "Rows");
    let found = carried(nominal(&form, "Rows"), form.types(), &form.contracts);
    let paths = found
        .iter()
        .map(|item| item.path.clone())
        .collect::<Vec<_>>();
    assert_eq!(
        paths,
        vec![vec![
            Step::Field(0),
            Step::Field(0),
            subscript(0),
            subscript(1)
        ]],
        "Leaf's invariant through the box, a segment and its element, and Strip's nowhere"
    );
}

/// [INV-2] the run a `&[T]` names carries its element's invariants one
/// subscript below it, counts that subscript among the steps on a way to them,
/// and carries nothing that two subscripts of the element already reach.
#[test]
fn a_run_is_a_type_of_one_subscript() {
    let form = form_of(&fork("Fork", "Leaf", 9), "Fork9");
    let set = |ty| {
        form.contracts
            .carried(Owner::Run(nominal(&form, ty)), form.types())
    };
    let CarriedSet::Within(two) = &*set("Fork1") else {
        panic!("two paths are within the limit");
    };
    let paths = two.iter().map(|item| item.path.clone()).collect::<Vec<_>>();
    assert_eq!(
        paths,
        vec![
            vec![subscript(0), Step::Field(0)],
            vec![subscript(0), Step::Field(1)]
        ]
    );
    let nine = set("Fork9");
    assert_eq!((excess(&nine).ways, excess(&nine).allowance()), (19, 304));

    let form = form_of(
        "struct Rows {\n  leaves: Box<Segments<Leaf>>;\n}\n\n",
        "Rows",
    );
    let rows = nominal(&form, "Rows");
    assert_eq!(carried(rows, form.types(), &form.contracts).len(), 1);
    let set = form.contracts.carried(Owner::Run(rows), form.types());
    assert!(
        matches!(&*set, CarriedSet::Within(none) if none.is_empty()),
        "{set:?}"
    );
}

/// [INV-2] a path meets no type twice: from a storage type whose element
/// holds that storage type again the walk ends at the element, and two types
/// that hold each other are each entered once.
#[test]
fn a_path_ends_before_a_type_it_has_met() {
    let items = "struct Tree {\n  n: u64;\n  kids: Box<Slots<Tree>>;\n  invariant small(tree): tree.n <= 9_u64;\n}\n\nstruct Ping {\n  pong: Option<Box<Pong>>;\n  leaf: Leaf;\n}\n\nstruct Pong {\n  ping: Option<Box<Ping>>;\n  leaf: Leaf;\n}\n\nstruct Root {\n  tree: Tree;\n  ping: Ping;\n}\n\n";
    let form = form_of(items, "Root");
    let kind = |ty: CheckedType| match ty {
        CheckedType::Nominal(nominal) => &form.nominals[nominal.0 as usize].kind,
        other => panic!("a nominal type: {other:?}"),
    };
    let CheckedNominalKind::Struct { fields } = kind(nominal(&form, "Tree")) else {
        panic!("Tree is a struct");
    };
    let CheckedNominalKind::Box { content, .. } = kind(fields[1].ty) else {
        panic!("kids is a box");
    };
    let paths = |ty: CheckedType| {
        carried(ty, form.types(), &form.contracts)
            .into_iter()
            .map(|item| item.path)
            .collect::<Vec<_>>()
    };
    assert_eq!(
        paths(content.read()),
        vec![vec![subscript(0)]],
        "the slots' own elements and no further"
    );
    let ping = paths(nominal(&form, "Ping"));
    assert_eq!(ping.len(), 2, "Ping's leaf and its Pong's: {ping:?}");
    assert_eq!(ping[0], vec![Step::Field(1)]);
    assert!(
        matches!(
            ping[1].as_slice(),
            [
                Step::Field(0),
                Step::Payload { field: 0, .. },
                Step::Field(0),
                Step::Field(1)
            ]
        ),
        "{ping:?}"
    );
}

/// [INV-2] a type has one entry in the unit's table, which every position of
/// that type reads.
#[test]
fn every_position_of_a_type_reads_one_entry() {
    let form = form_of(&fork("Fork", "Leaf", 9), "Fork9");
    for ty in ["Fork8", "Fork9"] {
        let ty = nominal(&form, ty);
        assert!(Arc::ptr_eq(&set_of(&form, ty), &set_of(&form, ty)));
    }
}
