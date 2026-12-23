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
