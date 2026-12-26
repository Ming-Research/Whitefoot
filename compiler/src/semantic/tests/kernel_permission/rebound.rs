//! [PAR-1, PAR-2, REF-1] a reference variable is a root of its own: a `set`
//! that rebinds it writes it, and every use of its name reads it.

use super::{assert_holds, assert_overlaps, concrete, grants, kind, only_loop, report};

/// [PAR-1] a rebinding and a later use of the name stay in order where the
/// use is an argument or the length of a range, and a write through another
/// variable that named the old place does not read the rebound one.
#[test]
fn a_rebinding_is_apart_from_what_does_not_use_the_name() {
    let functions = concrete(
        "fn put(slot: &u64) -> result: unit writes(slot) {\n  set slot^ = 9_u64;\n  return unit;\n}\n\nfn passed(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {\n  let p = &a^;\n  put(slot: p);\n  set p = &b^;\n  put(slot: p);\n  return unit;\n}\n\nfn ranged(v: &[u64]) -> result: u64 reads(v) contract {\n  requires 4_u64 <= v^.len;\n} {\n  let r = &v^[0_u64..4_u64];\n  set r = &v^[0_u64..2_u64];\n  let n = r^.len;\n  return n;\n}\n\nfn aliased(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {\n  let p = &a^;\n  set p^ = 3_u64;\n  let q = p;\n  set p = &b^;\n  set q^ = 5_u64;\n  set p^ = 1_u64;\n  return unit;\n}\n",
    );
    for (name, first, second, granted) in [
        ("passed", "set p = &b^", "put(slot: p)", false),
        ("ranged", "set r = &v^[0_u64..2_u64]", "let n = r^.len", false),
        ("aliased", "let q = p", "set p = &b^", false),
        ("aliased", "set p = &b^", "set q^ = 5_u64", true),
    ] {
        assert_eq!(grants(&functions, name, first, second), granted, "{first} and {second}: {}", report(&functions, name));
    }
}

/// [PAR-2, PAR-3] an iteration that rebinds a variable declared before the
/// loop writes what the next one reads, with a certificate and without one.
/// One that rebinds a variable it declared itself writes only its own.
#[test]
fn iterations_that_rebind_an_outer_reference_are_not_apart() {
    let moved = |header: &str| {
        format!(
            "fn moved(v: &[u64], out: &[u64]) -> result: unit reads(v), writes(out) contract {{\n  requires v^.len == out^.len;\n  requires 1_u64 <= v^.len;\n}} {{\n  let n = v^.len;\n  let p = &v^[0_u64];\n  for ({header}) {{\n    let seen = p^;\n    set out^[i] = seen;\n    set p = &v^[i];\n  }}\n  return unit;\n}}\n"
        )
    };
    let functions = concrete(&moved("i in 0_u64..n"));
    assert_ne!(kind(&only_loop(&functions, "moved").verdict), "granted", "{}", report(&functions, "moved"));
    assert_overlaps(&moved("\n    i in 0_u64..n,\n    apart(a, b) {\n    }\n  "), "moved");
    assert_holds(
        "fn own(v: &[u64], out: &[u64]) -> result: unit reads(v), writes(out) contract {\n  requires v^.len == out^.len;\n} {\n  let n = v^.len;\n  for (\n    i in 0_u64..n,\n    apart(a, b) {\n    }\n  ) {\n    let p = &v^[i];\n    set p = &v^[0_u64];\n    let seen = p^;\n    set out^[i] = seen;\n  }\n  return unit;\n}\n",
        "own",
    );
}

/// [PAR-1, REF-1] a member that rebinds the name on one path, or uses it in a
/// loop, a branch or a subscript inside it, still writes or reads the variable.
#[test]
fn a_rebinding_or_a_use_inside_a_nested_statement_is_an_access_of_the_member() {
    let functions = concrete(
        "fn chosen(a: &u64, b: &u64, flag: u64) -> result: unit writes(a), writes(b) {\n  let p = &a^;\n  if flag == 0_u64 {\n    set p = &b^;\n  }\n  set p^ = 1_u64;\n  return unit;\n}\n\nfn looped(v: &[u64], w: &[u64], out: &[u64]) -> result: unit reads(w), writes(out) contract {\n  requires 4_u64 <= v^.len;\n  requires 4_u64 <= w^.len;\n  requires 4_u64 <= out^.len;\n} {\n  let r = &v^[0_u64..4_u64];\n  set r = &w^[0_u64..4_u64];\n  for (i in 0_u64..4_u64) {\n    set out^[i] = r^[i];\n  }\n  return unit;\n}\n",
    );
    for (name, first, second) in [
        ("chosen", "if flag == 0_u64", "set p^ = 1_u64"),
        ("looped", "set r = &w^[0_u64..4_u64]", "for (i in 0_u64..4_u64)"),
    ] {
        assert!(!grants(&functions, name, first, second), "{first} and {second}: {}", report(&functions, name));
    }
}

/// [PAR-2] a reference variable that an outer iteration declares is its own:
/// rebinding it in an inner loop leaves the outer iterations apart and orders
/// the inner ones.
#[test]
fn an_inner_loop_rebinding_the_outer_iterations_reference_orders_the_inner_one_only() {
    let functions = concrete(
        "fn last(v: &[u64], out: &[u64]) -> result: unit reads(v), writes(out) contract {\n  requires v^.len == out^.len;\n} {\n  let n = v^.len;\n  for (i in 0_u64..n) {\n    let p = &v^[i];\n    for (j in 0_u64..n) {\n      let seen = p^;\n      set p = &v^[j];\n    }\n    let kept = p^;\n    set out^[i] = kept;\n  }\n  return unit;\n}\n",
    );
    let (_, permissions) = super::function(&functions, "last");
    let granted = permissions.loops.iter().map(|counted| kind(&counted.verdict) == "granted").collect::<Vec<_>>();
    assert_eq!(granted, [true, false], "{}", report(&functions, "last"));
}

/// Two key sets, and what reads one and what writes one.
const SETS: &str = "const letters: Array<u8, 2> =[97_u8, 98_u8];\n\nfn count_of(keys: &KeySet) -> result: u64 reads(keys) {\n  return keys^.len;\n}\n\nfn fill(keys: &KeySet) -> result: unit writes(keys) {\n  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);\n  return unit;\n}\n\n";

/// [PAR-1, SHARE-2, REF-1] a call through a reference variable reads or writes
/// what the variable may name at the call: the one place a `set` in the same
/// block gave it, every place a join or a loop's header leaves it, and not a
/// place it named only before or names only after.
#[test]
fn a_call_through_a_rebound_reference_reaches_the_places_it_may_name_there() {
    let named = |name: &str, row: &str, body: &str| {
        format!("fn {name}(keys: &KeySet, other: &KeySet, third: &KeySet, flag: Bool, n: u64) -> result: unit {row} {{\n{body}  return unit;\n}}\n\n")
    };
    let source = [
        SETS.to_owned(),
        named("straight", "reads(keys), writes(other)", "  let chosen = keys;\n  let before = count_of(keys: chosen);\n  set chosen = other;\n  let count = count_of(keys: keys);\n  fill(keys: chosen);\n"),
        named("before", "reads(other), writes(keys)", "  let chosen = keys;\n  let count = count_of(keys: other);\n  fill(keys: chosen);\n  set chosen = other;\n"),
        named("back", "reads(other), writes(keys)", "  let chosen = other;\n  let before = count_of(keys: chosen);\n  set chosen = keys;\n  let count = count_of(keys: keys);\n  fill(keys: chosen);\n"),
        named("branch", "writes(keys), writes(other)", "  let chosen = keys;\n  if flag {\n    set chosen = other;\n  }\n  let count = count_of(keys: keys);\n  fill(keys: chosen);\n"),
        named("branch_beside_a_third", "reads(third), writes(keys), writes(other)", "  let chosen = keys;\n  if flag {\n    set chosen = other;\n  }\n  let count = count_of(keys: third);\n  fill(keys: chosen);\n"),
        named("header", "writes(keys), writes(other)", "  let chosen = keys;\n  for (i in 0_u64..n) {\n    let count = count_of(keys: keys);\n    fill(keys: chosen);\n    set chosen = other;\n  }\n"),
    ]
    .concat();
    let functions = concrete(source.strip_suffix('\n').expect("each function ends with an empty line"));
    for (name, granted) in [
        ("straight", true),
        ("before", true),
        ("back", false),
        ("branch", false),
        ("branch_beside_a_third", true),
        ("header", false),
    ] {
        assert_eq!(grants(&functions, name, "let count = count_of", "fill(keys: chosen)"), granted, "{name}: {}", report(&functions, name));
    }
}

/// [PAR-1, OWN-7] the payloads of two variants of one enum overlap for a
/// permission, though a write of one changes no value read from the other
/// [STATE-3]: one variant's payload may lie where the other's does.
#[test]
fn the_payloads_of_two_variants_are_not_apart_for_a_permission() {
    let functions = concrete(
        "enum Side {\n  One(foo: u64);\n  Two(left: u64);\n}\n\nfn both(m: &Side, a: &u64, b: &u64) -> result: unit writes(m), writes(a), writes(b) {\n  let p = a;\n  let q = b;\n  match m^ {\n    One(foo: c) => {\n      set p = c;\n    }\n    Two(left: d) => {\n      set q = d;\n    }\n  }\n  set p^ = 1_u64;\n  set q^ = 2_u64;\n  set a^ = 3_u64;\n  return unit;\n}\n",
    );
    for (first, second, granted) in [("set p^ = 1_u64", "set q^ = 2_u64", false), ("set q^ = 2_u64", "set a^ = 3_u64", true)] {
        assert_eq!(grants(&functions, "both", first, second), granted, "{first} and {second}: {}", report(&functions, "both"));
    }
}

/// [PAR-1, SHARE-2] two targets of one atomic statement may select one entry
/// of one map, so writes through them stay in order.
#[test]
fn writes_through_two_targets_on_one_object_are_not_apart() {
    let functions = concrete(
        "fn put(entries: &Entries<u8>, at: u64, value: u8) -> result: unit writes(entries) {\n  if at < entries^.len {\n    set entries^[at] = Some<u8>(value: value);\n  }\n  return unit;\n}\n\nfn both_sets(store: &Shared<ConcurrentHashMap<u8>>, keys: &KeySet, other: &KeySet) -> result: unit reads(keys), reads(other), reads(store) waits {\n  atomic both = &store^[keys^], one = &store^[other^] {\n    put(entries: both, at: 1_u64, value: 9_u8);\n    put(entries: one, at: 0_u64, value: 4_u8);\n  }\n  return unit;\n}\n",
    );
    assert!(!grants(&functions, "both_sets", "put(entries: both", "put(entries: one"), "{}", report(&functions, "both_sets"));
}
