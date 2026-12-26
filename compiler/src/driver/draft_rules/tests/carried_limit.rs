//! [INV-2, REL-3] the limit on carried invariants under the draft's rules:
//! the position each refusal is reported at, what it names, and that it does
//! not wait on whether the new checker decides the function.

use super::{MAIN, assert_accepted, judge, rejected};
use crate::RuleSet;

const LEAF: &str = "struct Leaf {\n  v: u64;\n  invariant small(leaf): leaf.v <= 9_u64;\n}\n\n";

/// `levels` structs, each of two fields of the one before it, the first of
/// two `base`s.
fn fork(base: &str, levels: usize) -> String {
    (1..=levels)
        .map(|level| {
            let part = if level == 1 { base.to_owned() } else { format!("Fork{}", level - 1) };
            format!("struct Fork{level} {{\n  left: {part};\n  right: {part};\n}}\n\n")
        })
        .collect()
}

/// Checks that `items` over a nine-level fork are refused at the text `cited`,
/// on the line that holds `line`.
fn refused(items: &str, cited: &str, line: &str) {
    let source = format!("{LEAF}{}{items}{MAIN}", fork("Leaf", 9));
    let (failure, at) = rejected(&source, RuleSet::Draft);
    assert_eq!(
        (failure.rule_id(), failure.kind_name(), at),
        (Some("INV-2"), Some("CarriedInvariantOverLimit"), cited),
        "{failure}"
    );
    let number = usize::try_from(failure.location().expect("a location").line()).expect("a line");
    let written = source.lines().nth(number - 1).expect("the line");
    assert!(written.contains(line), "{written:?} holds {line:?}: {failure}");
}

/// [INV-2, REL-3, DIAG-1] each position that owes or gives a type's
/// invariants refuses a type over the limit at its own node: a parameter's
/// and a result's written type, a formation of a struct or of a variant whose
/// payload is over the limit with it, a call of a function the build supplies,
/// and an atomic statement's target, where the function has only the handle.
#[test]
fn each_position_refuses_a_type_over_the_limit_at_its_node() {
    refused("fn keep(tree: &Fork9) -> r: unit pure {\n  return unit;\n}\n", "Fork9", "tree: &Fork9");
    refused(
        "fn join(left: Fork8, right: Fork8) -> tree: Fork9 pure {\n  let tree = Fork9(left: left, right: right);\n  return tree;\n}\n",
        "Fork9",
        "-> tree: Fork9",
    );
    refused(
        "fn join(left: Fork8, right: Fork8) -> r: unit pure {\n  let tree = Fork9(left: left, right: right);\n  return unit;\n}\n",
        "Fork9(left: left, right: right)",
        "let tree",
    );
    refused(
        "enum Held {\n  Nothing();\n  Whole(left: Fork8, right: Fork8);\n}\n\nfn join(left: Fork8, right: Fork8) -> r: unit pure {\n  let whole = Held::Whole(left: left, right: right);\n  return unit;\n}\n",
        "Held::Whole(left: left, right: right)",
        "let whole",
    );
    refused(
        "fn share<fn make() -> tree: Fork9 pure>() -> r: unit pure {\n  let tree = make();\n  let handle = shared_new::<Fork9>(value: tree);\n  return unit;\n}\n",
        "shared_new::<Fork9>(value: tree)",
        "let handle",
    );
    refused(
        "struct State {\n  n: u64;\n  tree: Fork9;\n}\n\nfn touch(state: Shared<State>) -> r: unit pure waits {\n  atomic s = &state {\n    set s^.n = 0_u64;\n  }\n  return unit;\n}\n",
        "state",
        "atomic s = &state",
    );
}

/// [INV-2] a function whose state would take in a type over the limit is
/// refused at the written type that has it, a contract judged before its body
/// and one with no body included: one that calls a function before that
/// function's own refusal, one with a postcondition, and an interface member.
#[test]
fn a_type_over_the_limit_is_refused_where_a_contract_writes_it() {
    let calls = |result: &str| {
        format!("fn early() -> r: unit pure {{\n  let made = plant();\n  return unit;\n}}\n\nfn plant() -> made: {result} pure {{\n  loop {{\n  }}\n}}\n")
    };
    refused(&calls("Fork9"), "Fork9", "fn plant()");
    let ensures = "contract {\n  ensures r <= 3_u64;\n}";
    refused(&format!("fn keep(tree: &Fork9) -> r: u64 pure {ensures} {{\n  return 0_u64;\n}}\n"), "Fork9", "tree: &Fork9");
    let member = "contract {\n    ensures r <= 3_u64;\n  }";
    refused(&format!("interface Keep {{\n  fn keep(tree: &Fork9) -> r: u64 pure {member};\n}}\n"), "Fork9", "tree: &Fork9");
}

/// `levels` structs, each of three fields of the one before it, the first of
/// three leaves: five levels carry the leaf's invariant on 243 paths, where 15
/// distinct steps allow 240.
fn triples(levels: usize) -> String {
    (1..=levels)
        .map(|level| {
            let part = if level == 1 { "Leaf".to_owned() } else { format!("Triple{}", level - 1) };
            format!("struct Triple{level} {{\n  a: {part};\n  b: {part};\n  c: {part};\n}}\n\n")
        })
        .collect()
}

/// The construction of a `Triple` of `level`, or of a leaf at level 0, written
/// out: a const's name stands for no value of a struct [CONST-2].
fn written(level: usize) -> String {
    if level == 0 {
        return "Leaf(v: 1_u64)".to_owned();
    }
    let part = written(level - 1);
    format!("Triple{level}(a: {part}, b: {part}, c: {part})")
}

/// [INV-2, REL-3, CONST-2] a construction a `const` item writes forms a value
/// though no function has it, so a type over the limit is refused there, as
/// the element of an array too; a const within the limit is accepted, and the
/// active rules take the refused ones.
#[test]
fn a_const_items_construction_is_a_position() {
    let types = format!("{LEAF}{}", triples(5));
    let formed = written(5);
    for item in [
        format!("const table: Triple5 = {formed};\n"),
        format!("const table: Array<Triple5, 1> =[{formed}];\n"),
    ] {
        let source = format!("{types}{item}{MAIN}");
        let (failure, at) = rejected(&source, RuleSet::Draft);
        assert_eq!(
            (failure.rule_id(), failure.kind_name(), at),
            (Some("INV-2"), Some("CarriedInvariantOverLimit"), formed.as_str()),
            "{failure}"
        );
        assert_accepted(&source, RuleSet::Active);
    }
    let within = written(4);
    assert_accepted(&format!("{types}const table: Triple4 = {within};\n{MAIN}"), RuleSet::Draft);
}

/// [INV-2] a type at its allowance is accepted at a position, and so is a
/// type over it that no position is of: a shared handle owns no part.
#[test]
fn a_type_at_its_allowance_is_accepted() {
    let items = "fn keep(tree: &Fork8, handle: Shared<Fork9>) -> r: unit pure {\n  return unit;\n}\n";
    assert_accepted(&format!("{LEAF}{}{items}{MAIN}", fork("Leaf", 9)), RuleSet::Draft);
}

/// [INV-2, DIAG-1] the payload names the instance at the position, the
/// instance that declares the invariant, the first path to it, and the two
/// counts; the array repair is offered only where the invariant is still
/// carried past one subscript more.
#[test]
fn a_refusal_names_the_instances_the_path_and_the_counts() {
    let pair = "struct Pair<T> {\n  left: T;\n  right: T;\n}\n\n";
    let nested = (0..9).fold("Leaf".to_owned(), |part, _| format!("Pair<{part}>"));
    let source = format!("{LEAF}{pair}fn keep(tree: &{nested}) -> r: unit pure {{\n  return unit;\n}}\n{MAIN}");
    let (failure, _) = rejected(&source, RuleSet::Draft);
    let text = format!("{failure}\n");
    let carrying = format!("\n  carrying: {nested}\n");
    for field in [
        carrying.as_str(),
        "\n  declaring: Leaf\n",
        "\n  path: left.left.left.left.left.left.left.left.left\n",
        "\n  steps: 18\n",
        "\n  allowed_paths: 288\n",
        "in one array",
    ] {
        assert!(text.contains(field), "{field:?} in {text}");
    }
    let strip = "struct Strip {\n  cells: Array<u64, 4>;\n  invariant(strip): forall low(k in 0_u64..strip^.cells.len): strip^.cells[k] <= 9_u64;\n}\n\nstruct Row {\n  strips: Array<Strip, 2>;\n}\n\n";
    let keep = "fn keep(tree: &Fork9) -> r: unit pure {\n  return unit;\n}\n";
    let source = format!("{strip}{}{keep}{MAIN}", fork("Row", 9));
    let (failure, _) = rejected(&source, RuleSet::Draft);
    assert_eq!(failure.rule_id(), Some("INV-2"), "{failure}");
    let text = format!("{failure}\n");
    assert!(text.contains("left.strips[_]\n"), "{text}");
    assert!(!text.contains("in one array"), "a third bound variable would lose the invariant: {text}");
}

/// [INV-2] the limit is the draft's: the active rules, which carry no
/// invariant below a payload, take the same program.
#[test]
fn the_active_rules_have_no_limit() {
    let items = "fn keep(tree: &Fork9) -> r: unit pure {\n  return unit;\n}\n";
    let source = format!("{LEAF}{}{items}{MAIN}", fork("Leaf", 9));
    assert!(judge(&source, RuleSet::Active).is_ok());
}
