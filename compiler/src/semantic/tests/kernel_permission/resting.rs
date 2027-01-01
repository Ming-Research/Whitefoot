//! [PAR-1, PAR-2, PAR-3] a permission that rests on what a member before
//! establishes is none: an obligation of an iteration, or the separation of
//! its accesses, that only a header invariant gives. Where one loop is inside
//! another, the two are taken together only where neither rests on what an
//! iteration before one of them establishes.

use super::{
    Apart, MAIN, assert_holds, assert_overlaps, certified_loop, function, judged, kind, report,
};

/// Each counted loop of `name` in source order: whether it is granted, and the function's report
/// with the checker's outcome. The checker rejects some programs here, so every inventory is read;
/// none where it rejects one before the permissions are judged.
fn loops(source: &str, name: &str) -> (Vec<bool>, String) {
    let (outcome, groups) = judged(&format!("{source}{MAIN}"));
    let functions = groups
        .into_iter()
        .flat_map(|group| group.functions)
        .collect::<Vec<_>>();
    if functions.iter().all(|judged| judged.function != name) {
        return (
            Vec::new(),
            format!("{name} is not judged; the outcome is {outcome}"),
        );
    }
    let (_, permissions) = function(&functions, name);
    let granted = permissions
        .loops
        .iter()
        .map(|counted| kind(&counted.verdict) == "granted")
        .collect();
    (
        granted,
        format!("the outcome is {outcome}:\n{}", report(&functions, name)),
    )
}

/// The loops of `name` granted are those of `expected`.
fn assert_granted(source: &str, name: &str, expected: &[bool]) {
    let (granted, shown) = loops(source, name);
    assert_eq!(granted, expected, "{shown}");
}

/// The outermost loop of `name` has no permission, and the report says why in
/// the words `reason`.
fn assert_rests(source: &str, name: &str, reason: &str) {
    let (granted, shown) = loops(source, name);
    assert_eq!(granted.first(), Some(&false), "{shown}");
    assert!(shown.contains(reason), "{reason}: {shown}");
}

fn replaced(source: &str, from: &str, to: &str) -> String {
    let changed = source.replace(from, to);
    assert_ne!(changed, source, "{from} is written in the program");
    changed
}

/// The inner loop's `low` places its read within the four elements of the outer
/// iteration, and nothing else does: `at` is only below a million where it is
/// read.
const INNER_SEPARATES: &str = r#"fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000000_u64;
  requires steps <= seen^.len;
} {
  for (
    k in 0_u64..count,
    apart(a, b) {
    }
  ) {
    let base = k * 4_u64;
    if base < out^.len {
      set out^[base] = k;
    }
    if k < 1_u64 {
      let total = 0_u64;
      for (
        j in 0_u64..steps,
        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
      ) {
        if 0_u64 < j {
          let before = j - 1_u64;
          let at = seen^[before];
          if at < 1000000_u64 {
            let p = base + at;
            if p < out^.len {
              let v = out^[p];
              set total = total +wrap v;
            }
          }
        }
        let near = seen^[j];
        if near >= 4_u64 {
          loop @spin {
            let idle = 0_u64;
          }
        }
      }
      if base < out^.len {
        set out^[base] = total;
      }
    }
  }
  return 0_u64;
}
"#;

/// The same one loop deeper, where the invariant of either inner loop places
/// the read.
const EITHER_SEPARATES: &str = r#"fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= 1000000_u64;
  requires steps <= seen^.len;
} {
  for (
    k in 0_u64..count,
    apart(a, b) {
    }
  ) {
    let base = k * 4_u64;
    if base < out^.len {
      set out^[base] = k;
    }
    let total = 0_u64;
    for (
      i in 0_u64..steps,
      invariant forall mid(x in 0_u64..i): seen^[x] < 4_u64
    ) {
      for (
        j in 0_u64..steps,
        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
      ) {
        if 0_u64 < i {
          if 0_u64 < j {
            let at = seen^[0_u64];
            if at < 1000000_u64 {
              let p = base + at;
              if p < out^.len {
                let v = out^[p];
                set total = total +wrap v;
              }
            }
          }
        }
        let near = seen^[j];
        if near >= 4_u64 {
          loop @spin {
            let idle = 0_u64;
          }
        }
      }
      let here = seen^[i];
      if here >= 4_u64 {
        loop @halt {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#;

/// Either loop's invariant gives the bound of `data^[at]`, once each of the two
/// has had an iteration before.
const TWO_LAYERS: &str = r#"fn both(n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
  requires n <= seen^.len;
} {
  for (
    k in 0_u64..n,
    invariant forall outer(x in 0_u64..k): seen^[x] < data^.len
  ) {
    for (
      j in 0_u64..n,
      invariant forall inner(y in 0_u64..j): seen^[y] < data^.len
    ) {
      if 0_u64 < k {
        if 0_u64 < j {
          let at = seen^[0_u64];
          let v = data^[at];
        }
      }
      let near = seen^[j];
      if near >= data^.len {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
    let here = seen^[k];
    if here >= data^.len {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

/// Either outer loop's invariant makes the elements the certified loop writes at
/// distinct.
const THREE: &str = r#"fn deep(n: u64, order: &[u64]) -> result: u64 reads(order) contract {
  requires n <= order^.len;
} {
  for (
    p in 0_u64..n,
    invariant forall one(x in 0_u64..p, y in 0_u64..x): order^[x] != order^[y]
  ) {
    for (
      q in 0_u64..n,
      invariant forall two(x in 0_u64..q, y in 0_u64..x): order^[x] != order^[y]
    ) {
      let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
      if 2_u64 <= p {
        if 2_u64 <= q {
          for (
            k in 0_u64..2_u64,
            apart(i, j) {
            }
          ) {
            let at = order^[k];
            if at < 16_u64 {
              set own.inner[at] = k;
            }
          }
        }
      }
      let near = order^[q];
      for (
        z in 0_u64..q,
        invariant forall fresh(y in 0_u64..z): near != order^[y]
      ) {
        let other = order^[z];
        if near == other {
          loop @spin {
            let idle = 0_u64;
          }
        }
      }
    }
    let here = order^[p];
    for (
      z in 0_u64..p,
      invariant forall fresh(y in 0_u64..z): here != order^[y]
    ) {
      let other = order^[z];
      if here == other {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#;

/// The outer loop never completes an iteration, and the bound of `seen^[k]`'s
/// value follows from the inner loop's `low` or, at the first value of `k`
/// alone, from the requirement.
const ONCE_NESTED: &str = r#"fn once(count: u64, n: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
  requires n <= seen^.len;
  requires forall first(x in 0_u64..1_u64): seen^[x] < data^.len;
} {
  for (k in 0_u64..count) {
    for (
      j in 0_u64..n,
      invariant forall low(x in 0_u64..j): seen^[x] < data^.len
    ) {
      if k < j {
        let at = seen^[k];
        let v = data^[at];
      }
      let near = seen^[j];
      if near >= data^.len {
        loop @halt {
          let idle = 0_u64;
        }
      }
    }
    loop @spin {
      let idle = 0_u64;
    }
  }
  return 0_u64;
}
"#;

/// The certificate of the loop of `k` needs the outer loop's `distinct`, which
/// the outer iterations before establish.
const NESTED_CERTIFICATE: &str = r#"fn nested(count: u64, order: &[u64]) -> result: u64 reads(order) contract {
  requires count <= order^.len;
} {
  for (
    p in 0_u64..count,
    invariant forall distinct(x in 0_u64..p, y in 0_u64..x): order^[x] != order^[y]
  ) {
    let own = box_array_filled::<u64>(count: 16_u64, value: 0_u64);
    for (
      k in 0_u64..p,
      apart(i, j) {
        use distinct(i, j);
        use distinct(j, i);
      }
    ) {
      let at = order^[k];
      if at < 16_u64 {
        set own.inner[at] = k;
      }
    }
    let here = order^[p];
    for (
      q in 0_u64..p,
      invariant forall fresh(y in 0_u64..q): here != order^[y]
    ) {
      let other = order^[q];
      if here == other {
        loop @spin {
          let idle = 0_u64;
        }
      }
    }
  }
  return 0_u64;
}
"#;

/// `both` writes `pair[at]` and `pair[1]`, apart only where `at` is 0. Only the
/// loop's `low` says so.
const ALIAS: &str = r#"fn both(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {
  set a^ = 1_u64;
  set b^ = 2_u64;
  return unit;
}

fn trail(count: u64, seen: &[u64]) -> result: u64 reads(seen) contract {
  requires count <= seen^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < 1_u64
  ) {
    let pair = box_array_filled::<u64>(count: 2_u64, value: 0_u64);
    if 0_u64 < k {
      let before = k - 1_u64;
      let at = seen^[before];
      if at < 2_u64 {
        both(a: &pair.inner[at], b: &pair.inner[1_u64]);
      }
    }
    let here = seen^[k];
    if here >= 1_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

/// `Zeroes` holds zeros alone, which `v` is by the loop's `low` alone.
const CONSTRUCTED: &str = r#"struct Zeroes {
  cells: Array<u64, 1>;
  invariant(c): forall zero(k in 0_u64..c^.cells.len): c^.cells[k] == 0_u64;
}

fn built(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= seen^.len;
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] == 0_u64
  ) {
    if 0_u64 < k {
      let before = k - 1_u64;
      let v = seen^[before];
      let cells = array_filled::<u64, 1>(value: v);
      let zeroes = Zeroes(cells: cells);
      set out^[k] = zeroes.cells[0_u64];
    }
    let here = seen^[k];
    if here != 0_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
  }
  return 0_u64;
}
"#;

/// The value is a zero of its own.
const CONSTRUCTED_ALONE: &str = r#"struct Zeroes {
  cells: Array<u64, 1>;
  invariant(c): forall zero(k in 0_u64..c^.cells.len): c^.cells[k] == 0_u64;
}

fn built(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= out^.len;
} {
  for (k in 0_u64..count) {
    let cells = array_filled::<u64, 1>(value: 0_u64);
    let zeroes = Zeroes(cells: cells);
    set out^[k] = zeroes.cells[0_u64];
  }
  return 0_u64;
}
"#;

/// An invariant that no obligation of the body needs.
const RANGE_KEPT: &str = r#"fn kept(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {
  requires count <= seen^.len;
  requires count <= out^.len;
} {
  for (
    k in 0_u64..count,
    invariant forall low(x in 0_u64..k): seen^[x] < 9_u64
  ) {
    let here = seen^[k];
    if here >= 9_u64 {
      loop @spin {
        let idle = 0_u64;
      }
    }
    set out^[k] = here;
  }
  return 0_u64;
}
"#;

/// The call's requirement follows from the loop's range.
const CALLED_ALONE: &str = r#"fn same(k: u64, done: u64) -> result: u64 pure contract {
  requires k <= done;
  ensures result == k;
  ensures result <= done;
} {
  return k;
}

fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done == k,
    apart(i, j) {
    }
  ) {
    let at = same(k: k, done: count);
    invariant here: at == k;
    if at < out^.len {
      set out^[at] = k;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

/// Each iteration writes within its own four elements, by the inner loop's
/// `small`, which the iteration derives itself. Its `bounded` says nothing of the
/// writes.
const KEPT_INNER: &str = r#"fn trail(count: u64, limit: u64, out: &[u64]) -> result: unit writes(out) contract {
  requires count <= 1000_u64;
  requires limit <= 9_u64;
} {
  for (
    k in 0_u64..count,
    invariant bounded: limit <= 9_u64,
    apart(i, j) {
    }
  ) {
    let base = k * 4_u64;
    let y = 0_u64;
    for (
      r in 0_u64..4_u64,
      invariant small: y <= r
    ) {
      let at = base +wrap y;
      if at < out^.len {
        set out^[at] = k;
      }
      set y = y +wrap 1_u64;
    }
  }
  return unit;
}
"#;

/// The same with a header invariant that every iteration carries on.
const KEPT_INNER_COUNTED: &str = r#"fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {
  requires count <= 1000_u64;
} {
  let done = 0_u64;
  for (
    k in 0_u64..count,
    invariant counted: done <= k,
    apart(i, j) {
    }
  ) {
    let base = k * 4_u64;
    let y = 0_u64;
    for (
      r in 0_u64..4_u64,
      invariant small: y <= r
    ) {
      let at = base +wrap y;
      if at < out^.len {
        set out^[at] = k;
      }
      set y = y +wrap 1_u64;
    }
    set done = done +wrap 1_u64;
  }
  return done;
}
"#;

/// `goal` in an iteration that `at < data^.len` holds in by the loop's `low`
/// alone.
fn looked(goal: &str) -> String {
    format!(
        "fn need(at: u64, most: u64) -> result: u64 pure contract {{\n  requires at < most;\n}} {{\n  return at;\n}}\n\nfn looked(count: u64, seen: &[u64], data: &[u64], out: &[u64]) -> result: u64 reads(seen), reads(data), writes(out) contract {{\n  requires count <= seen^.len;\n  requires count <= out^.len;\n}} {{\n  for (\n    k in 0_u64..count,\n    invariant forall low(x in 0_u64..k): seen^[x] < data^.len\n  ) {{\n    if 0_u64 < k {{\n      let before = k - 1_u64;\n      let at = seen^[before];\n{goal}      set out^[k] = v;\n    }}\n    let here = seen^[k];\n    if here >= data^.len {{\n      loop @spin {{\n        let idle = 0_u64;\n      }}\n    }}\n  }}\n  return 0_u64;\n}}\n"
    )
}

/// [PAR-1] an obligation that only the loop's header invariant derives rests
/// on the iterations before, whatever kind it is. A local invariant is none,
/// and its relation is no fact where only the header invariant derives it, so
/// the subscript after it is what rests. No proof of the last body uses the
/// invariant.
#[test]
fn a_loop_whose_obligation_rests_on_its_header_invariant_is_not_granted() {
    for (goal, reason) in [
        ("      let v = data^[at];\n", "the bound of a subscript"),
        ("      let v = at + 1_u64;\n", "the domain of an operation"),
        (
            "      let v = need(at: at, most: data^.len);\n",
            "a requirement of a call",
        ),
        (
            "      invariant mid: at < data^.len;\n      let v = data^[at];\n",
            "the bound of a subscript `[at]`",
        ),
    ] {
        assert_rests(&looked(goal), "looked", reason);
    }
    assert_granted(&looked("      let v = at;\n"), "looked", &[true]);
    assert_granted(
        &looked("      invariant mid: at < data^.len;\n      let v = at;\n"),
        "looked",
        &[true],
    );
}

/// [PAR-1, INV-2] the invariant of a type is owed where a value is built, and
/// the report names the construction, not the type's clause.
#[test]
fn a_construction_resting_on_the_header_invariant_is_not_granted() {
    assert_rests(
        CONSTRUCTED,
        "built",
        "an invariant of a type `Zeroes(cells: cells)",
    );
    assert_granted(CONSTRUCTED_ALONE, "built", &[true]);
}

/// [PAR-1, OP-11] the specification's exchange owes no invariant of its operands' types, so none
/// denies a loop anything.
#[test]
fn an_exchange_of_values_with_invariants_leaves_the_loop_granted() {
    let source = replaced(
        RANGE_KEPT,
        "    set out^[k] = here;\n",
        "    let one = Sealed(value: 1_u64);\n    let two = Sealed(value: 2_u64);\n    swap(first: &one, second: &two);\n    set out^[k] = one.value;\n",
    );
    let sealed =
        "nocopy struct Sealed {\n  value: u64;\n  invariant small(it): it.value <= 30_u64;\n}\n\n";
    assert_granted(&format!("{sealed}{source}"), "kept", &[true]);
}

/// [PAR-1, REL-3] an inner loop's invariant is an obligation of the iteration
/// around it. `behind` holds at the inner loop's next round because
/// `k <= done`, which only the outer loop's `counted` gives; at or below `k`
/// it holds in every iteration.
#[test]
fn an_inner_invariant_resting_on_the_loop_around_it_leaves_that_loop_not_granted() {
    let source = |limit: &str| {
        format!(
            "fn trail(count: u64, out: &[u64]) -> result: u64 writes(out) contract {{\n  requires count <= out^.len;\n}} {{\n  let done = 0_u64;\n  for (\n    k in 0_u64..count,\n    invariant counted: done == k\n  ) {{\n    let y = 0_u64;\n    for (\n      r in 0_u64..2_u64,\n      invariant behind: y <= {limit}\n    ) {{\n      set y = k;\n    }}\n    set out^[k] = k;\n    set done = done +wrap 1_u64;\n  }}\n  return done;\n}}\n"
        )
    };
    assert_rests(&source("done"), "trail", "an invariant of an inner loop");
    let (granted, shown) = loops(&source("k"), "trail");
    assert_eq!(granted.first(), Some(&true), "{shown}");
}

/// [PAR-1, EFF-5] two reference arguments of one call are apart in the
/// iteration that makes it, or its loop has no permission.
#[test]
fn a_call_whose_arguments_are_apart_by_the_header_invariant_alone_is_not_granted() {
    assert_rests(ALIAS, "trail", "are not proved apart");
    let guarded = replaced(ALIAS, "at < 2_u64", "at < 1_u64");
    let required = replaced(
        ALIAS,
        "  requires count <= seen^.len;\n",
        "  requires count <= seen^.len;\n  requires forall small(x in 0_u64..count): seen^[x] < 1_u64;\n",
    );
    for source in [&guarded, &required] {
        assert_granted(source, "trail", &[true]);
    }
}

/// [PAR-1, REF-2] so is a reference kept through a write in the iteration:
/// the walk that judges the iteration answers every question about places,
/// not a call's two arguments alone.
#[test]
fn a_reference_kept_through_a_write_by_the_header_invariant_alone_is_not_granted() {
    let kept = replaced(
        &replaced(
            &replaced(
                ALIAS,
                "    let pair = box_array_filled::<u64>(count: 2_u64, value: 0_u64);\n",
                "    let empty = Item(value: 0_u64);\n    let pair = array_filled::<Item, 2>(value: empty);\n",
            ),
            "        both(a: &pair.inner[at], b: &pair.inner[1_u64]);\n",
            "        let kept = &pair[at].value;\n        put(items: &pair, at: 1_u64);\n        let read = kept^;\n",
        ),
        "fn trail(",
        "struct Item {\n  value: u64;\n}\n\nfn put(items: &Array<Item, 2>, at: u64) -> result: unit writes(items[at]) contract {\n  requires at < 2_u64;\n} {\n  set items^[at] = Item(value: 3_u64);\n  return unit;\n}\n\nfn trail(",
    );
    assert_rests(&kept, "trail", "are not proved apart");
    assert_granted(
        &replaced(&kept, "if at < 2_u64 {", "if at < 1_u64 {"),
        "trail",
        &[true],
    );
}

/// [PAR-1, STATE-5] in order the only iteration that runs is at the lower
/// endpoint, as `first` says, so the bound is proved; overlapped, the
/// iteration at 1 reads outside `data`.
#[test]
fn a_loop_that_never_completes_and_states_its_first_value_is_not_granted() {
    let source = "fn first(count: u64, data: &[u64]) -> result: u64 reads(data) contract {\n  requires 1_u64 <= data^.len;\n} {\n  for (\n    k in 0_u64..count,\n    invariant first: k == 0_u64\n  ) {\n    let v = data^[k];\n    loop @spin {\n      let idle = 0_u64;\n    }\n  }\n  return 0_u64;\n}\n";
    for source in [source, &replaced(source, "k == 0_u64", "k <= 0_u64")] {
        assert_rests(source, "first", "the bound of a subscript");
    }
}

/// [PAR-1] a header invariant nothing rests on costs no permission.
#[test]
fn a_loop_that_needs_no_header_invariant_keeps_its_permission() {
    assert_granted(RANGE_KEPT, "kept", &[true]);
    assert_granted(CALLED_ALONE, "trail", &[true]);
}

/// [PAR-1] an obligation that either of two loops' invariants derives rests
/// on neither loop's iterations alone, and on those of the two together: the
/// outer loop keeps its permission.
#[test]
fn an_obligation_either_loops_invariant_derives_leaves_the_outer_loop_granted() {
    assert_granted(TWO_LAYERS, "both", &[true, false]);
    assert_granted(ONCE_NESTED, "once", &[true, false]);
}

/// [PAR-1, PAR-3] the same for a certificate: one that either outer loop's
/// invariant proves is taken together with one of the two, and one that the
/// outer loop's alone proves leaves that loop without a permission. The loops
/// after them hold `fresh`, which nothing inside them needs.
#[test]
fn an_inner_certificate_and_the_loops_it_rests_on_are_not_all_granted() {
    let (granted, shown) = loops(THREE, "deep");
    assert_eq!(granted[..3], [true, false, true], "{shown}");
    let (granted, shown) = loops(NESTED_CERTIFICATE, "nested");
    assert_eq!(granted[..2], [false, true], "{shown}");
    assert!(
        shown.contains("is not derived without what the members before establish"),
        "{shown}"
    );
}

/// [PAR-1, PAR-3] the outer certificate holds by an inner loop's invariant,
/// which the inner iterations before establish: the outer loop keeps its
/// permission and the loop it rests on has none. Where a branch of the
/// iteration gives the bound every loop is granted.
#[test]
fn an_outer_certificate_keeps_its_permission_over_the_inner_loop_it_rests_on() {
    let local = replaced(
        INNER_SEPARATES,
        "if at < 1000000_u64 {\n",
        "if at < 1000000_u64 {\n            invariant small: at < 4_u64;\n",
    );
    let guarded = replaced(INNER_SEPARATES, "if at < 1000000_u64 {", "if at < 4_u64 {");
    let middle = "(\n      i in 0_u64..steps,\n      invariant forall mid(x in 0_u64..i): seen^[x] < 4_u64\n    )";
    let inner = "(\n        j in 0_u64..steps,\n        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64\n      )";
    for (source, expected) in [
        (INNER_SEPARATES, &[true, false][..]),
        (&local, &[true, false]),
        (&guarded, &[true, true]),
        (EITHER_SEPARATES, &[true, true, false]),
        (
            &replaced(EITHER_SEPARATES, middle, "(i in 0_u64..steps)"),
            &[true, true, false],
        ),
        (
            &replaced(EITHER_SEPARATES, inner, "(j in 0_u64..steps)"),
            &[true, false, true],
        ),
    ] {
        assert_granted(source, "spread", expected);
    }
}

/// [PAR-1, PAR-2] the same of an outer loop with no certificate, whose
/// accesses are apart by the inner loop's invariant.
#[test]
fn a_loop_with_no_certificate_keeps_its_permission_over_the_inner_loop_it_rests_on() {
    let plain = replaced(
        INNER_SEPARATES,
        "(\n    k in 0_u64..count,\n    apart(a, b) {\n    }\n  )",
        "(k in 0_u64..count)",
    );
    assert_granted(&plain, "spread", &[true, false]);
    assert_granted(
        &replaced(&plain, "if at < 1000000_u64 {", "if at < 4_u64 {"),
        "spread",
        &[true, true],
    );
}

/// [PAR-1] a loop's invariants hold after it, where its iterations have all
/// completed: a certificate that rests on one there, or a bound, takes no
/// permission from either loop. Without the invariant nothing bounds `y`.
#[test]
fn an_invariant_read_after_its_loop_rests_on_no_iteration_before() {
    let source = |header: &str| {
        format!(
            "fn settled(count: u64, data: &[u64], out: &[u64]) -> result: u64 writes(out) contract {{\n  requires count <= 1000_u64;\n}} {{\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let base = k * 8_u64;\n    let y = 0_u64;\n    for ({header}) {{\n      set y = y +wrap 1_u64;\n    }}\n    let at = base +wrap y;\n    if at < out^.len {{\n      set out^[at] = k;\n    }}\n  }}\n  return 0_u64;\n}}\n"
        )
    };
    let kept = source("\n      r in 0_u64..4_u64,\n      invariant small: y <= r\n    ");
    assert_granted(&kept, "settled", &[true, true]);
    let bounded = replaced(
        &kept,
        "  requires count <= 1000_u64;\n",
        "  requires count <= 1000_u64;\n  requires 5_u64 <= data^.len;\n",
    );
    let bounded = replaced(&bounded, "= k;\n", "= data^[y];\n");
    let bounded = replaced(&bounded, "u64 writes(out)", "u64 reads(data), writes(out)");
    assert_granted(&bounded, "settled", &[true, true]);
    let (granted, shown) = loops(&source("r in 0_u64..4_u64"), "settled");
    assert_eq!(granted.first(), Some(&false), "{shown}");
}

/// [PAR-2, PAR-3] an inner invariant that each outer iteration derives itself
/// separates the outer iterations.
#[test]
fn a_certificate_resting_on_an_inner_invariant_the_iteration_derives_holds() {
    for source in [KEPT_INNER, KEPT_INNER_COUNTED] {
        assert_holds(source, "trail");
    }
}

/// `v` is `goal` by the loop's own `low` where `own`, and by the requirement
/// where not. `form` is an operation whose domain says the same of `v`.
fn formed(items: &str, goal: &str, form: &str, own: bool) -> String {
    let (requires, header) = if own {
        (
            String::new(),
            format!("    invariant forall low(x in 0_u64..k): seen^[x] {goal},\n"),
        )
    } else {
        (
            format!("  requires forall low(x in 0_u64..count): seen^[x] {goal};\n"),
            String::new(),
        )
    };
    let not = if goal == "== 1_u64" {
        "!= 1_u64"
    } else {
        "> 9_u64"
    };
    format!(
        "{items}fn trail(count: u64, seen: &[u64], order: &[u64], out: &[u64]) -> result: u64 reads(seen), reads(order), writes(out) contract {{\n  requires count <= seen^.len;\n  requires count <= 1000_u64;\n  requires 9_u64 <= order^.len;\n{requires}}} {{\n  for (\n    k in 0_u64..count,\n{header}    apart(i, j) {{\n    }}\n  ) {{\n    if 0_u64 < k {{\n      let before = k - 1_u64;\n      let v = seen^[before];\n{form}    }}\n    let here = seen^[k];\n    let some = order^[0_u64];\n    if here {not} {{\n      loop @spin {{\n        let idle = 0_u64;\n      }}\n    }}\n  }}\n  return 0_u64;\n}}\n"
    )
}

/// [PAR-1, PAR-2] what an operation's domain gives of its operands or result
/// is a fact of the iteration only where the iteration derives the domain
/// itself. Each form follows from the header invariant alone and would
/// separate the writes, so its certificate rejects; by the requirement the
/// same program's holds.
#[test]
fn a_form_whose_domain_rests_on_a_range_header_invariant_separates_nothing() {
    let wide = "      let base = k * 4294967296_u64;\n      let at = base +wrap v;\n      if at < out^.len {\n        set out^[at] = k;\n      }\n";
    let near = |form: &str| {
        format!(
            "      if v <= 1_u64 {{\n{form}        let at = k +wrap v;\n        if at < out^.len {{\n          set out^[at] = k;\n        }}\n      }}\n"
        )
    };
    let limited = "fn limited(value: u64) -> result: u64 pure contract {\n  requires value <= 9_u64;\n  ensures result <= 9_u64;\n  ensures result == value;\n} {\n  return value;\n}\n\n";
    let taken = "        let own = slots_new::<u64, 4>();\n        for (\n          r in 0_u64..v,\n          invariant grown: own.len == r\n        ) {\n          place_back(window: &own, value: r);\n        }\n        let popped = take_back(window: &own);\n";
    let mut failures = Vec::new();
    for (what, items, goal, form) in [
        (
            "a difference",
            "",
            "<= 9_u64",
            format!("      let rest = 9_u64 - v;\n{wide}"),
        ),
        (
            "a conversion",
            "",
            "<= 9_u64",
            format!("      let narrow = cvt::<u64, u8>(v);\n{wide}"),
        ),
        (
            "a range",
            "",
            "<= 9_u64",
            format!(
                "      invariant within: v <= 9_u64;\n      let part = &order^[v..9_u64];\n      let n = part^.len;\n{wide}"
            ),
        ),
        (
            "a call",
            limited,
            "<= 9_u64",
            format!("      let same = limited(value: v);\n{wide}"),
        ),
        (
            "a product",
            "",
            "<= 9_u64",
            format!(
                "      invariant within: v <= 9_u64;\n      let big = v * 4294967296_u64;\n{wide}"
            ),
        ),
        (
            "a remainder",
            "",
            "== 1_u64",
            format!(
                "      invariant within: v == 1_u64;\n      let rest = 5_u64 % v;\n{}",
                replaced(wide, "+wrap v", "+wrap rest")
            ),
        ),
        ("a taken element", "", "== 1_u64", near(taken)),
    ] {
        for own in [true, false] {
            let (permission, apart, shown) =
                certified_loop(&formed(items, goal, &form, own), "trail");
            let wrong = if own {
                !matches!(apart, Apart::Rejects { .. })
            } else {
                apart != Apart::Holds || permission != "granted"
            };
            if wrong {
                failures.push(format!("{what}, by the header invariant {own}: {shown}"));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    assert_overlaps(&formed("", "<= 9_u64", wide, true), "trail");
}

/// A loop with the header invariant `own` and with `body` in it, in a function
/// that makes `before` first. `Make::make` is a function-kind formal, whose
/// requirement a call of it owes [CALL-6].
fn beside_formal(before: &str, own: &str, body: &str) -> String {
    format!(
        "interface Make {{\n  fn make(value: u64) -> result: u64 pure contract {{\n    requires value <= 1_u64;\n  }};\n}}\n\nfn same(value: u64) -> result: u64 pure contract {{\n  requires value <= 1_u64;\n}} {{\n  return value;\n}}\n\nbinding Same : Make {{\n  make = same;\n}}\n\nfn relay<interface Make>(limit: u64) -> result: u64 pure {{\n{before}  for (\n    i in 0_u64..2_u64,\n    invariant {own}\n  ) {{\n{body}  }}\n  return 0_u64;\n}}\n\nfn use_relay() -> result: u64 pure {{\n  return relay::<Same>(limit: 1_u64);\n}}\n"
    )
}

/// [PAR-1, CALL-6] a call through a function parameter owes the formal's
/// requirement as any call does its callee's: derived in the loop's body or
/// before the loop, it denies no permission.
#[test]
fn a_call_through_a_function_parameter_denies_no_permission() {
    let single = "nonnegative: 0_u64 <= limit";
    let range = "forall nonnegative(q in 0_u64..limit): 0_u64 <= q";
    for own in [single, range] {
        let before = "  let first = Make::make(value: 1_u64);\n";
        assert_granted(
            &beside_formal(before, own, "    let count = i;\n"),
            "relay",
            &[true],
        );
        for inner in [single, range] {
            let inner = inner.replace("nonnegative", "inner");
            let within = format!(
                "    for (\n      j in 0_u64..2_u64,\n      invariant {inner}\n    ) {{\n      let count = j;\n    }}\n"
            );
            assert_granted(&beside_formal("", own, &within), "relay", &[true, true]);
            let owed = format!("    let made = Make::make(value: i);\n{within}");
            assert_granted(&beside_formal("", own, &owed), "relay", &[true, true]);
        }
    }
}

/// `y` stays within `data` by the middle loop's `kept`, which its next round
/// owes from what `low` gives once the innermost loop has ended.
const KEPT_BETWEEN: &str = r#"fn carried(count: u64, steps: u64, seen: &[u64], data: &[u64]) -> result: u64 reads(seen), reads(data) contract {
  requires 1_u64 <= steps;
  requires steps <= seen^.len;
  requires 5_u64 <= data^.len;
} {
  for (k in 0_u64..count) {
    let y = 0_u64;
    for (
      i in 0_u64..3_u64,
      invariant kept: y <= 4_u64
    ) {
      for (
        j in 0_u64..steps,
        invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
      ) {
        let v = data^[y];
        let near = seen^[j];
        if near >= 4_u64 {
          loop @spin {
            let idle = 0_u64;
          }
        }
      }
      set y = seen^[0_u64];
    }
  }
  return 0_u64;
}
"#;

/// [PAR-1] a fact that a loop in order between two permitted ones carries
/// from its round before is one of the state before the innermost loop's first
/// iteration, established inside the one outer iteration: it takes no
/// permission from either, as it takes none without the outer loop.
#[test]
fn a_fact_of_the_state_before_the_innermost_loop_denies_no_permission() {
    let alone = replaced(
        KEPT_BETWEEN,
        "  for (k in 0_u64..count) {",
        "  if 0_u64 < count {",
    );
    assert_granted(&alone, "carried", &[false, true]);
    assert_granted(KEPT_BETWEEN, "carried", &[true, false, true]);
}

/// [PAR-1, PAR-3] nor does it where the certificate of a loop inside the
/// innermost of them rests on that fact: at `y` of 8 one iteration's second
/// write would meet the next one's first.
#[test]
fn a_fact_of_the_state_before_the_innermost_loop_keeps_a_certificate_inside_it() {
    let certified = "        let own = box_array_filled::<u64>(count: 64_u64, value: 0_u64);\n        for (\n          m in 0_u64..4_u64,\n          apart(p, q) {\n          }\n        ) {\n          let at = m * 8_u64;\n          let far = at +wrap y;\n          if at < 64_u64 {\n            set own.inner[at] = m;\n          }\n          if far < 64_u64 {\n            set own.inner[far] = m;\n          }\n        }\n";
    let source = replaced(KEPT_BETWEEN, "        let v = data^[y];\n", certified);
    let source = replaced(&source, ", data: &[u64]", "");
    let source = replaced(&source, ", reads(data)", "");
    let source = replaced(&source, "  requires 5_u64 <= data^.len;\n", "");
    assert_granted(&source, "carried", &[true, false, true, true]);
}

/// [PAR-1] nor where a further permitted loop lies between: what holds after
/// the loop of `j` is found with what holds after the loops around it.
#[test]
fn a_fact_kept_under_two_permitted_loops_denies_no_permission() {
    let start = KEPT_BETWEEN
        .find("    let y = 0_u64;\n")
        .expect("the outer loop's body is written");
    let end = KEPT_BETWEEN
        .find("  }\n  return 0_u64;\n")
        .expect("the outer loop ends");
    let within = KEPT_BETWEEN[start..end]
        .lines()
        .map(|line| format!("  {line}\n"))
        .collect::<String>();
    let source = format!(
        "{}    for (h in 0_u64..2_u64) {{\n{within}    }}\n{}",
        &KEPT_BETWEEN[..start],
        &KEPT_BETWEEN[end..]
    );
    assert_granted(&source, "carried", &[true, true, false, true]);
}

/// [STATE-5, PAR-1, PAR-3] the inner loop's body never completes, so in order
/// it writes at `base` alone, and overlapped anywhere in its range. Stated at
/// its header, `j == 0` separates the outer iterations and is no fact of the
/// inner ones, so the outer loop alone is permitted. Unstated it separates
/// nothing, and a range within the outer iteration's four elements does.
#[test]
fn an_inner_loop_that_never_completes_is_apart_for_every_binder_or_not_overlapped() {
    let source = |header: &str| {
        format!(
            "fn placed(count: u64, n: u64, out: &[u64]) -> result: u64 writes(out) contract {{\n  requires count <= 1000_u64;\n  requires n <= 1000_u64;\n}} {{\n  for (\n    k in 0_u64..count,\n    apart(a, b) {{\n    }}\n  ) {{\n    let base = k * 4_u64;\n    for ({header}\n      apart(p, q) {{\n      }}\n    ) {{\n      let at = base + j;\n      if at < out^.len {{\n        set out^[at] = k;\n      }}\n      loop @spin {{\n        let idle = 0_u64;\n      }}\n    }}\n  }}\n  return 0_u64;\n}}\n"
        )
    };
    assert_granted(
        &source("\n      j in 0_u64..n,\n      invariant first: j == 0_u64,"),
        "placed",
        &[true, false],
    );
    assert_granted(&source("\n      j in 0_u64..n,"), "placed", &[false, true]);
    assert_granted(
        &source("\n      j in 0_u64..4_u64,"),
        "placed",
        &[true, true],
    );
}

/// [PAR-1] the outer certificate rests on the first inner loop's `small` after
/// that loop has ended; the second inner loop, judged after both are
/// permitted, takes nothing from it.
#[test]
fn a_later_sibling_takes_no_fact_an_ended_loop_left_the_outer_certificate() {
    assert_granted(
        "fn twice(count: u64, out: &[u64]) -> result: u64 writes(out) contract {\n  requires count <= 1000_u64;\n} {\n  for (\n    k in 0_u64..count,\n    apart(a, b) {\n    }\n  ) {\n    let base = k * 8_u64;\n    let y = 0_u64;\n    for (\n      r in 0_u64..4_u64,\n      invariant small: y <= r\n    ) {\n      set y = y +wrap 1_u64;\n    }\n    let at = base +wrap y;\n    if at < out^.len {\n      set out^[at] = k;\n    }\n    let t = 0_u64;\n    for (\n      s in 0_u64..4_u64,\n      invariant tiny: t <= s\n    ) {\n      set t = t +wrap 1_u64;\n    }\n  }\n  return 0_u64;\n}\n",
        "twice",
        &[true, true, true],
    );
}

/// [PAR-1] what the innermost loop leaves once it has ended is no fact of its
/// next execution's iterations: the middle loop's first round has none before
/// it, so `seen^[0]` is bounded inside by `low` alone. With the middle loop
/// carrying that bound itself, from a requirement, it is.
#[test]
fn what_an_ended_loop_leaves_is_no_fact_of_its_own_iterations() {
    let inside = replaced(
        KEPT_BETWEEN,
        "        let v = data^[y];\n",
        "        if 0_u64 < j {\n          let at = seen^[0_u64];\n          let v = data^[at];\n        }\n",
    );
    let (granted, shown) = loops(&inside, "carried");
    assert_eq!(granted, [true, false, false], "{shown}");
    assert!(shown.contains("the bound of a subscript"), "{shown}");
    let required = replaced(
        &inside,
        "  requires 5_u64 <= data^.len;\n",
        "  requires 5_u64 <= data^.len;\n  requires forall small(x in 0_u64..1_u64): seen^[x] < 4_u64;\n",
    );
    assert_granted(&required, "carried", &[true, false, true]);
}

/// [PAR-1, REL-6] a callee's range requirement is an obligation of the
/// iteration that makes the call, and the report names the call. By the
/// caller's own requirement the loop keeps its permission.
#[test]
fn a_range_requirement_resting_on_the_header_invariant_names_the_call() {
    let source = "fn first(part: &[u64], n: u64) -> result: u64 reads(part) contract {\n  requires n <= part^.len;\n  requires forall small(x in 0_u64..n): part^[x] < 4_u64;\n} {\n  if 0_u64 < n {\n    return part^[0_u64];\n  }\n  return 0_u64;\n}\n\nfn summed(count: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {\n  requires count <= seen^.len;\n  requires count <= out^.len;\n} {\n  for (\n    k in 0_u64..count,\n    invariant forall low(x in 0_u64..k): seen^[x] < 4_u64\n  ) {\n    let v = first(part: seen, n: k);\n    set out^[k] = v;\n    let here = seen^[k];\n    if here >= 4_u64 {\n      loop @spin {\n        let idle = 0_u64;\n      }\n    }\n  }\n  return 0_u64;\n}\n";
    assert_rests(
        source,
        "summed",
        "a requirement of a call `first(part: seen, n: k)",
    );
    let own = replaced(
        source,
        "  requires count <= out^.len;\n",
        "  requires count <= out^.len;\n  requires forall small(x in 0_u64..count): seen^[x] < 4_u64;\n",
    );
    assert_granted(&own, "summed", &[true]);
}
