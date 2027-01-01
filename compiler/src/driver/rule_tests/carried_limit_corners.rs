//! [INV-2, REL-3] corners of the limit's positions through the front end: a result list, a supplied
//! call that is no shared object's, generic functions, a generic const, a type with more paths than
//! a checker could list, and the places that own no part the rule follows.

use super::{MAIN, assert_accepted, rejected};
use crate::CompilationFailure;

const LEAF: &str = "struct Leaf {\n  v: u64;\n  invariant small(leaf): leaf.v <= 9_u64;\n}\n\n";

const PAIR: &str = "struct Pair<T> {\n  left: T;\n  right: T;\n}\n\n";

/// `levels` structs, each of two fields of the one before it, the first of
/// two leaves.
fn fork(levels: usize) -> String {
    (1..=levels)
        .map(|level| {
            let part = if level == 1 {
                "Leaf".to_owned()
            } else {
                format!("Fork{}", level - 1)
            };
            format!("struct Fork{level} {{\n  left: {part};\n  right: {part};\n}}\n\n")
        })
        .collect()
}

/// `Pair` applied `levels` times to `base`.
fn pairs(base: &str, levels: usize) -> String {
    (0..levels).fold(base.to_owned(), |part, _| format!("Pair<{part}>"))
}

/// The INV-2 refusal of `source` at the text `cited` of a line that holds
/// `line`.
fn refused(source: &str, cited: &str, line: &str) -> CompilationFailure {
    let (failure, at) = rejected(source);
    assert_eq!((failure.rule_id(), at), (Some("INV-2"), cited), "{failure}");
    let number = usize::try_from(failure.location().expect("a location").line()).expect("a line");
    let written = source.lines().nth(number - 1).expect("the line");
    assert!(
        written.contains(line),
        "{written:?} holds {line:?}: {failure}"
    );
    failure
}

/// Each result of a list is a position with its own written type, so the
/// refusal is at the second result where only it is over the limit.
#[test]
fn a_result_list_is_refused_at_the_result_over_the_limit() {
    let items = "fn share<fn make() -> tree: Fork9 pure>() -> (count: u64, tree: Fork9) pure {\n  let tree = make();\n  return 0_u64, tree;\n}\n";
    refused(
        &format!("{LEAF}{}{items}{MAIN}", fork(9)),
        "Fork9",
        "-> (count: u64, tree: Fork9)",
    );
}

/// Any call of a function the build supplies is a position, a box's formation
/// as a shared object's.
#[test]
fn a_box_formed_of_a_type_over_the_limit_is_refused_at_the_call() {
    let items = "fn keep<fn make() -> tree: Fork9 pure>() -> r: unit pure {\n  let tree = make();\n  let owner = box_new::<Fork9>(value: tree);\n  return unit;\n}\n";
    refused(
        &format!("{LEAF}{}{items}{MAIN}", fork(9)),
        "box_new::<Fork9>(value: tree)",
        "let owner",
    );
}

/// A generic function no call instantiates is judged at its symbolic instance
/// where the type over the limit names no parameter of it.
#[test]
fn a_generic_function_never_called_is_judged() {
    let items = "fn keep<T>(tree: &Fork9, item: &T) -> r: unit pure {\n  return unit;\n}\n";
    refused(
        &format!("{LEAF}{}{items}{MAIN}", fork(9)),
        "Fork9",
        "tree: &Fork9",
    );
}

/// A generic function whose parameter is within the limit for one argument
/// and over it for another is refused for the second alone, and the refusal
/// names that instance.
#[test]
fn a_generic_function_is_refused_at_the_instance_over_the_limit() {
    let written = pairs("T", 5);
    // A reference to the whole tree gives its invariants. A frozen object's
    // value is no part of its handle [TYPE-12], so `hand` has no position over
    // the limit, and the limit is judged before what the call owes.
    let within = |levels: usize| {
        let (part, whole) = (pairs("Leaf", levels), pairs("Leaf", levels + 5));
        format!(
            "{LEAF}{PAIR}fn keep<T>(tree: &{written}) -> r: unit pure {{\n  return unit;\n}}\n\nfn hand(tree: &{whole}) -> r: unit pure {{\n  keep::<{part}>(tree: tree);\n  return unit;\n}}\n{MAIN}"
        )
    };
    let program = |levels: usize, call: &str| {
        format!(
            "{LEAF}{PAIR}fn keep<T>(tree: &{written}) -> r: unit pure {{\n  return unit;\n}}\n\nfn hand(tree: &Frozen<{}>) -> r: unit pure {{\n{call}  return unit;\n}}\n{MAIN}",
            pairs("Leaf", levels + 5)
        )
    };
    assert_accepted(&within(3));
    assert_accepted(&program(4, ""));
    let source = program(
        4,
        &format!("  keep::<{}>(tree: &tree^.inner);\n", pairs("Leaf", 4)),
    );
    let failure = refused(&source, &written, "fn keep<T>");
    let text = format!("{failure}\n");
    let carrying = format!("\n  carrying: {}\n", pairs("Leaf", 9));
    for field in [
        carrying.as_str(),
        "\n  declaring: Leaf\n",
        "\n  steps: 18\n",
        "\n  allowed_paths: 288\n",
    ] {
        assert!(text.contains(field), "{field:?} in {text}");
    }
}

/// A const whose type is a nest of generic instances is judged with the
/// invariants those instances carry.
#[test]
fn a_const_of_generic_instances_is_a_position() {
    let trio = "struct Trio<T> {\n  a: T;\n  b: T;\n  c: T;\n}\n\n";
    let nested = |levels: usize| {
        (0..levels).fold(
            ("Leaf".to_owned(), "Leaf(v: 1_u64)".to_owned()),
            |(ty, value), _| {
                (
                    format!("Trio<{ty}>"),
                    format!("Trio<{ty}>(a: {value}, b: {value}, c: {value})"),
                )
            },
        )
    };
    let (ty, value) = nested(4);
    assert_accepted(&format!("{LEAF}{trio}const table: {ty} = {value};\n{MAIN}"));
    let (ty, value) = nested(5);
    let source = format!("{LEAF}{trio}const table: {ty} = {value};\n{MAIN}");
    let failure = refused(&source, &value, "const table");
    assert!(
        format!("{failure}\n").contains(&format!("\n  carrying: {ty}\n")),
        "{failure}"
    );
}

/// Forty levels hold 2^40 paths: the whole check refuses the parameter, so no
/// pass before or beside the limit lists them.
#[test]
fn a_type_with_unlistable_paths_is_refused_by_the_whole_check() {
    let items = "fn keep(tree: &Fork40) -> r: unit pure {\n  return unit;\n}\n";
    let failure = refused(
        &format!("{LEAF}{}{items}{MAIN}", fork(40)),
        "Fork40",
        "tree: &Fork40",
    );
    let text = format!("{failure}\n");
    assert!(
        text.contains("\n  steps: 80\n") && text.contains("\n  allowed_paths: 1280\n"),
        "{text}"
    );
}

/// The run a `&Run<T>` names is a position as a slice's is, named by the
/// parameter's own type.
#[test]
fn a_run_of_a_segment_is_named_by_its_own_type() {
    let items = "fn keep(trees: &Run<Fork9>) -> r: unit pure {\n  return unit;\n}\n";
    let failure = refused(
        &format!("{LEAF}{}{items}{MAIN}", fork(9)),
        "Run<Fork9>",
        "trees: &Run<Fork9>",
    );
    let text = format!("{failure}\n");
    for said in [
        "\n  carrying: &Run<Fork9>\n",
        "pass the parts of an element as values of their own in place of `&Run<Fork9>`, so that no one parameter holds",
    ] {
        assert!(text.contains(said), "{said:?} in {text}");
    }
}

/// A frozen handle's value is a root of its own, and a map's entries take no
/// integer offset: neither is a part the rule follows, so a type over the
/// limit is within reach of each and the function is accepted, an atomic
/// statement over the map included.
#[test]
fn places_that_own_no_part_are_no_position() {
    let items = "fn look(frozen: &Frozen<Fork9>) -> r: unit pure {\n  return unit;\n}\n\nfn count(map: Shared<ConcurrentHashMap<Fork9>>) -> counted: u64 pure waits {\n  let counted = 0_u64;\n  atomic all = &map {\n    set counted = map_count::<Fork9>(map: all);\n  }\n  return counted;\n}\n";
    assert_accepted(&format!("{LEAF}{}{items}{MAIN}", fork(9)));
}
