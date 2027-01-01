//! [PAR-1, PAR-4] what the checker answers beside its verdicts, for lowering: which accumulated
//! cells two iterations may share, and whether two statements of a run may be handed out together
//! for the storage one releases and the other borrows.

use super::{
    Apart, BOUNDED_APART, FunctionRecord, MAIN, concrete, concrete_of, function, judged, kind,
    only_loop, report,
};
use crate::OverlapLowering;
use crate::lowering::tests::overlap_storage::{
    DISPLACED_OWNERS, IGNORED_OWNING_RANGE, OWNING_RANGE_VISIT, SWAPPED_SIBLINGS,
};
use crate::lowering::tests::with_checked;
use crate::semantic::overlap::{Permitted, ProgramOverlap, Split};

/// Whether two iterations may share each cell the loop number `at` of `name`
/// accumulates, in the order of the cells.
fn shared(functions: &[FunctionRecord], name: &str, at: usize) -> Vec<bool> {
    let counted = &function(functions, name).1.loops[at];
    assert_eq!(
        kind(&counted.verdict),
        "granted",
        "{}",
        report(functions, name)
    );
    counted
        .cells
        .iter()
        .map(|cell| counted.shared.iter().any(|write| write.node == cell.node))
        .collect()
}

/// A cell each iteration has to itself is accumulated in place; one two
/// iterations may meet in is not. What the test before the update says of the
/// subscript counts.
#[test]
fn a_cell_is_shared_where_two_iterations_may_meet_in_it() {
    let cases = [
        ("own", "set hist[k] = hist[k] +wrap 1_u64;", vec![false]),
        (
            "read",
            "if x < 8_u64 {\n      set hist[x] = hist[x] +wrap 1_u64;\n    }",
            vec![true],
        ),
        (
            "guarded",
            "if x == k {\n      set hist[x] = hist[x] +wrap 1_u64;\n    }",
            vec![false],
        ),
        ("scalar", "set total = total +wrap x;", vec![true]),
    ];
    let source = cases
        .iter()
        .map(|(name, body, _)| {
            format!("fn {name}(a: &Array<u64, 8>) -> result: u64 reads(a) {{\n  let hist = array_filled::<u64, 8>(value: 0_u64);\n  let total = 0_u64;\n  for (k in 0_u64..8_u64) {{\n    let x = a^[k];\n    {body}\n  }}\n  return total +wrap hist[0_u64];\n}}\n")
        })
        .collect::<Vec<_>>()
        .join("\n");
    let functions = concrete(&source);
    for (name, _, expected) in cases {
        assert_eq!(
            shared(&functions, name, 0),
            expected,
            "{}",
            report(&functions, name)
        );
        assert!(only_loop(&functions, name).outlives, "{name}");
    }
}

/// [PAR-3] in a loop whose certificate holds, a cell only a step of it
/// separates is each iteration's own; one at a subscript no step speaks of is
/// shared, though the certificate says nothing against it.
#[test]
fn a_certified_loop_shares_the_cells_its_certificate_does_not_separate() {
    let source = BOUNDED_APART
        .replace("mirror: &[u64], pos", "mirror: &[u64], h: &[u64], pos")
        .replace("out: &[u64])", "out: &[u64], sums: &[u64], hist: &[u64])")
        .replace("reads(mirror), writes(out)", "reads(mirror), reads(h), writes(out), writes(sums), writes(hist)")
        .replace("  requires pos^.len", "  requires h^.len == mirror^.len;\n  requires pos^.len")
        .replace(
            "      set out^[e] = k;\n    }\n",
            "      set out^[e] = k;\n      if e < sums^.len {\n        set sums^[e] = sums^[e] +wrap k;\n      }\n    }\n    let x = h^[k];\n    if x < hist^.len {\n      set hist^[x] = hist^[x] +wrap 1_u64;\n    }\n",
        );
    // The checker's verdict on it is no concern here.
    let functions = judged(&format!("{source}{MAIN}"))
        .1
        .into_iter()
        .flat_map(|group| group.functions)
        .collect::<Vec<_>>();
    assert_eq!(
        only_loop(&functions, "scatter_bounded").apart,
        Some(Apart::Holds),
        "{}",
        report(&functions, "scatter_bounded")
    );
    assert_eq!(
        shared(&functions, "scatter_bounded", 0),
        [false, true],
        "{}",
        report(&functions, "scatter_bounded")
    );
}

/// [PAR-4] a call may accumulate through two arguments, and each is answered
/// apart: the array the split describes says nothing of the scalar beside it,
/// so with both shared no split describes the loop, and with the second a cell
/// of each iteration's own the array alone is reduced.
#[test]
fn each_argument_a_call_accumulates_through_is_answered_apart() {
    let source = |total: &str| {
        format!(
            "fn bump(hist: &Array<u64, 8>, total: &u64, at: u64) -> result: unit writes(hist), writes(total) contract {{\n  requires at < 8_u64;\n}} {{\n  set hist^[at] = hist^[at] +wrap 1_u64;\n  set total^ = total^ +wrap 1_u64;\n  return unit;\n}}\n\nfn count(a: &Array<u64, 8>) -> result: u64 reads(a) {{\n  let hist = array_filled::<u64, 8>(value: 0_u64);\n  let sums = array_filled::<u64, 8>(value: 0_u64);\n  let total = 0_u64;\n  for (k in 0_u64..8_u64) {{\n    let at = a^[k];\n    if at < 8_u64 {{\n      bump(hist: &hist, total: {total}, at: at);\n    }}\n  }}\n  return total +wrap hist[0_u64] +wrap sums[0_u64];\n}}\n"
        )
        .replace("return total +wrap hist[0_u64] +wrap sums[0_u64];", "let both = total +wrap hist[0_u64];\n  return both +wrap sums[0_u64];")
    };
    for (total, arguments, families) in [
        ("&total", vec![Some(0), Some(1)], None),
        ("&sums[k]", vec![Some(0)], Some(1)),
    ] {
        let functions = concrete(&source(total));
        let shown = report(&functions, "count");
        let counted = only_loop(&functions, "count");
        assert_eq!(kind(&counted.verdict), "granted", "{total}: {shown}");
        assert_eq!(
            counted
                .shared
                .iter()
                .map(|write| write.argument)
                .collect::<Vec<_>>(),
            arguments,
            "{total}: {shown}"
        );
        let table = function(&functions, "count")
            .0
            .overlap
            .as_ref()
            .expect("the function's table");
        let split = &table.loops[0].split;
        assert_eq!(
            (*split != Split::Undescribed).then(|| split.indexed().len()),
            families,
            "{total}: {split:?}"
        );
    }
}

/// [PAR-1] an answer rests on nothing that an iteration before establishes in
/// any loop overlapped too. The inner loop's `low` is all that places its
/// write within the outer iteration's four elements, so where both loops are
/// overlapped the outer iterations may share the cell; not where the test in
/// front of the write places it.
#[test]
fn an_answer_rests_on_no_loop_inside_that_is_overlapped_too() {
    let source = |bound: &str| {
        format!(
            r#"fn spread(count: u64, steps: u64, seen: &[u64], out: &[u64]) -> result: u64 reads(seen), writes(out) contract {{
  requires count <= 1000000_u64;
  requires steps <= seen^.len;
}} {{
  for (k in 0_u64..count) {{
    let base = k * 4_u64;
    for (
      j in 0_u64..steps,
      invariant forall low(x in 0_u64..j): seen^[x] < 4_u64
    ) {{
      if 0_u64 < j {{
        let before = j - 1_u64;
        let at = seen^[before];
        if at < {bound} {{
          let p = base + at;
          if p < out^.len {{
            set out^[p] = out^[p] +wrap 1_u64;
          }}
        }}
      }}
      let near = seen^[j];
      if near >= 4_u64 {{
        loop @spin {{
          let idle = 0_u64;
        }}
      }}
    }}
  }}
  return 0_u64;
}}
{MAIN}"#
        )
    };
    for (bound, outer) in [("1000000_u64", true), ("4_u64", false)] {
        let functions = judged(&source(bound))
            .1
            .into_iter()
            .flat_map(|group| group.functions)
            .collect::<Vec<_>>();
        let shown = report(&functions, "spread");
        assert_eq!(
            shared(&functions, "spread", 0),
            [outer],
            "the outer loop below {bound}:\n{shown}"
        );
        assert_eq!(
            shared(&functions, "spread", 1),
            [true],
            "the inner loop below {bound}:\n{shown}"
        );
    }
}

/// The boundaries of the runs of `name`, by the names of their two
/// statements, and whether each is a conflict, every end having a place in
/// the state.
fn boundaries(source: &str, name: &str) -> Vec<(String, String, bool)> {
    let (outcome, groups) = judged(source);
    assert_eq!(outcome, "accepted");
    let functions = concrete_of(groups);
    let (record, permissions) = function(&functions, name);
    assert_eq!(permissions.unplaced, 0, "{name}");
    let table = record.overlap.as_ref().expect("the function's table");
    table
        .storage
        .iter()
        .map(|pair| {
            (
                pair.first_name.clone(),
                pair.second_name.clone(),
                pair.conflict.is_some(),
            )
        })
        .collect()
}

/// [PAR-1, OWN-7] the checker answers whether two ends are apart for each kind of end: owning
/// ranges by what bounds them, a range only borrowed, the old owner a `set` displaces, and an owner
/// slot loaded on the way.
#[test]
fn storage_ends_are_apart_where_the_state_shows_it() {
    let found = |source: &str, name: &str| {
        boundaries(source, name)
            .into_iter()
            .map(|(_, _, conflict)| conflict)
            .collect::<Vec<_>>()
    };
    // The two recursive calls, and each with the `let` after them.
    assert!(!found(OWNING_RANGE_VISIT, "visit").is_empty());
    assert!(
        found(OWNING_RANGE_VISIT, "visit")
            .iter()
            .all(|conflict| !conflict)
    );
    let last = |source: &str| {
        let pairs = boundaries(source, "pair");
        let pair = pairs
            .iter()
            .find(|(first, second, _)| first == "replace" && second == "ignore");
        pair.unwrap_or_else(|| panic!("the two calls are in one run: {pairs:?}"))
            .2
    };
    assert!(!last(IGNORED_OWNING_RANGE));
    assert!(last(
        &IGNORED_OWNING_RANGE.replace("&values^[middle..count]", "&values^[0_u64..middle]")
    ));
    let displaced = format!("{DISPLACED_OWNERS}{MAIN}");
    for (name, expected) in [
        ("pair_conflicting", true),
        ("pair_disjoint", false),
        ("pair_scalar", false),
    ] {
        let pairs = boundaries(&displaced, name);
        let set = pairs
            .iter()
            .find(|(_, second, _)| second == "a set statement");
        assert_eq!(set.map(|pair| pair.2), Some(expected), "{name}: {pairs:?}");
    }
    assert_eq!(found(SWAPPED_SIBLINGS, "take").first(), Some(&false));
}

/// [PAR-1, OWN-7] the same of two storage ends. Only a fact that an earlier
/// member of a layer overlapped too establishes places the released range below
/// the one borrowed: the header invariant of the loop around the run, a call
/// before the borrow in a run inside the second statement, and one between the
/// two in their own run. So the two meet; not where a test or a requirement
/// says the same.
#[test]
fn a_storage_end_is_apart_by_no_fact_of_a_member_before() {
    let (helpers, _) = IGNORED_OWNING_RANGE
        .split_once("fn pair(")
        .expect("the calls are declared first");
    let source = |pair: &str| {
        format!(
            r#"{helpers}enum Arm {{
  Active();
  Inactive();
}}

fn check(a: &Bool) -> result: Arm pure {{
  return Arm::Active();
}}

fn confirm(middle: u64, low: u64) -> result: u64 pure contract {{
  ensures result == low;
  ensures middle <= result;
}} {{
  loop @spin {{
    if middle <= low {{
      return low;
    }}
  }}
}}

{pair}{MAIN}"#
        )
    };
    let around = r#"fn pair(values: &[Box<u64>], seen: &[u64], count: u64) -> result: unit reads(seen), writes(values) contract {
  requires count <= 1000000_u64;
  requires count <= seen^.len;
} {
  for (
    j in 0_u64..count,
    invariant forall small(x in 0_u64..j): seen^[x] < 4_u64
  ) {
    if 0_u64 < j {
      let before = j - 1_u64;
      let at = seen^[before];
      if at < 8_u64 {
        let base = j * 8_u64;
        let middle = base + at;
        let low = base + 4_u64;
        let high = base + 8_u64;
        if high <= values^.len {
          replace(values: &values^[base..middle]);
          ignore(values: &values^[low..high]);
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
  return unit;
}
"#;
    let straight = |rest: &str| {
        format!(
            "fn pair(values: &[Box<u64>], middle: u64, low: u64, count: u64, x: Bool) -> result: unit writes(values) contract {{\n  requires middle <= count;\n  requires low <= count;\n  requires count <= values^.len;\n}} {{\n  replace(values: &values^[0_u64..middle]);\n{rest}  return unit;\n}}\n"
        )
    };
    let inside = straight(
        "  match check(a: &x) {\n    Active() => {\n      let kept = confirm(middle: middle, low: low);\n      ignore(values: &values^[low..count]);\n    }\n    Inactive() => {\n    }\n  }\n",
    );
    let own = straight(
        "  let kept = confirm(middle: middle, low: low);\n  ignore(values: &values^[low..count]);\n",
    );
    let test = ("if at < 8_u64 {", "if at < 4_u64 {");
    let requirement = (
        "  requires middle <= count;\n",
        "  requires middle <= count;\n  requires middle <= low;\n",
    );
    let mut found = Vec::new();
    for (layer, pair, (fact, given), second, loops, runs) in [
        ("around", around, test, "ignore", 1, 1),
        ("inside", &inside, requirement, "check", 0, 2),
        ("own", &own, requirement, "ignore", 0, 1),
    ] {
        assert_eq!(pair.matches(fact).count(), 1, "{layer}");
        for pair in [pair, &pair.replace(fact, given)] {
            let (outcome, groups) = judged(&source(pair));
            assert_eq!(outcome, "accepted", "{layer}");
            let functions = concrete_of(groups);
            let shown = report(&functions, "pair");
            let (_, permissions) = function(&functions, "pair");
            let granted = permissions
                .loops
                .iter()
                .filter(|counted| kind(&counted.verdict) == "granted")
                .count();
            let calls = |run: &&Vec<_>| {
                permissions
                    .storage
                    .iter()
                    .any(|pair| run.contains(&pair.first))
            };
            assert_eq!(
                (granted, permissions.runs.iter().filter(calls).count()),
                (loops, runs),
                "{layer}: {:?}\n{shown}",
                permissions.runs
            );
            assert_eq!(permissions.unplaced, 0, "{layer}");
            let boundary = permissions
                .storage
                .iter()
                .find(|pair| pair.first_name == "replace" && pair.second_name == second);
            let boundary =
                boundary.unwrap_or_else(|| panic!("{layer}: {:?}\n{shown}", permissions.storage));
            found.push((layer, boundary.conflict.is_some()));
        }
    }
    let expected = ["around", "inside", "own"]
        .map(|layer| [(layer, true), (layer, false)])
        .concat();
    assert_eq!(found, expected);
}

/// A loop of which one iteration alone, the last, touches storage from before
/// the loop: the certificate holds as no two iterations have
/// `rest == 1`. By name, its row, what it does there, what it returns, and what
/// that is in order.
type LastAlone = (&'static str, &'static str, &'static str, &'static str, u64);

/// The program of `cases`, whose `main` exits with the sum of one power
/// of two for each function that does not return what it does in order, by its
/// place there.
fn last_alone(cases: &[LastAlone]) -> String {
    let mut source = "struct Cell {\n  x: u64;\n  y: u64;\n}\n\n".to_owned();
    let mut calls = String::new();
    for (place, (name, row, update, result, expected)) in cases.iter().enumerate() {
        source.push_str(&format!(
            "fn {name}(out: &[u64]) -> result: u64 {row} contract {{\n  requires 0_u64 < out^.len;\n}} {{\n  let total = 5_u64;\n  let one = Cell(x: 0_u64, y: 0_u64);\n  let count = out^.len;\n  let last = count - 1_u64;\n  for (\n    k in 0_u64..count,\n    apart(i, j) {{\n    }}\n  ) {{\n    let rest = count - k;\n    if rest == 1_u64 {{\n      {update}\n    }}\n  }}\n  return {result};\n}}\n\n"
        ));
        calls.push_str(&format!(
            "  let got{place} = {name}(out: &out.inner[0_u64..400000_u64]);\n  if got{place} != {expected}_u64 {{\n    set code = code +wrap {}_u8;\n  }}\n",
            1_u8 << place
        ));
    }
    format!(
        "{source}fn main() -> status: std::process::ExitStatus pure {{\n  let code = 0_u8;\n  let out = box_array_filled::<u64>(count: 400000_u64, value: 0_u64);\n{calls}  return std::process::exit_status(code: code);\n}}\n"
    )
}

/// The exit status of the program of `cases` lowered by the table the checker's permission of its
/// loops gives, or why it does not lower, with how each loop splits.
fn last_alone_status(cases: &[LastAlone]) -> (Result<Option<i32>, String>, Vec<Split>) {
    let source = last_alone(cases);
    let functions = judged(&source)
        .1
        .into_iter()
        .flat_map(|group| group.functions)
        .collect::<Vec<_>>();
    // The active certificate has no place for a write of a field, so the
    // program is lowered without the certificates, which are erased.
    let plain = source.replace(
        "for (\n    k in 0_u64..count,\n    apart(i, j) {\n    }\n  ) {",
        "for (k in 0_u64..count) {",
    );
    assert_ne!(plain, source);
    with_checked(plain.as_bytes(), |mut checked| {
        let mut each = vec![Permitted::default(); checked.data.functions.len()];
        for &(name, ..) in cases {
            let shown = report(&functions, name);
            let counted = only_loop(&functions, name);
            assert_eq!(counted.apart, Some(Apart::Holds), "{name}: {shown}");
            assert_eq!(kind(&counted.verdict), "granted", "{name}: {shown}");
            assert!(
                counted.shared.is_empty() && counted.outlives,
                "{name}: {counted:?}"
            );
            let id = checked
                .data
                .functions
                .iter()
                .find(|function| function.name == name)
                .expect("the function is checked")
                .id;
            each[id.0 as usize].loops = function(&functions, name).1.permitted().loops;
        }
        let table = ProgramOverlap::of(&checked.data.functions, &checked.data.boundaries, each);
        let splits = cases
            .iter()
            .map(|(name, ..)| {
                let checked = checked
                    .data
                    .functions
                    .iter()
                    .find(|function| function.name == *name)
                    .expect("the function is checked");
                let [counted] = table
                    .function(checked.id)
                    .expect("the table has the function")
                    .loops
                    .as_slice()
                else {
                    panic!("{name} has one permitted loop");
                };
                counted.split.clone()
            })
            .collect();
        checked.data.overlap = table;
        let status = crate::lowering::lower_checked(checked, OverlapLowering::On)
            .map_err(|failure| format!("{failure:?}"))
            .map(|program| {
                let mut module = crate::emit_llvm(&program)
                    .expect("the loops emit")
                    .into_string();
                module.push_str(
                    &crate::driver::launcher::render(&program, "main")
                        .expect("the runner emits")
                        .render(),
                );
                crate::backend::tests::compile_and_run_with(&module, &[])
                    .status
                    .code()
            });
        (status, splits)
    })
}

/// [PAR-1] "under a permission every place holds, at the end of the overlapped
/// members, the value it holds when they execute in order". A certificate may
/// separate two iterations by their branches alone, so one iteration may use a
/// scalar from before the loop in any form, with no write shared: one whose
/// updated value the iteration also stores is no reduction, as a leaf's value
/// of it begins at the identity. Nor is a loop split that writes a field of a
/// binding from before it, which a leaf holds as a value.
#[test]
fn a_certified_loop_keeps_what_one_iteration_alone_does() {
    let (status, splits) = last_alone_status(&[
        (
            "counted",
            "reads(out.len)",
            "set total = total +wrap 1_u64;",
            "total",
            6,
        ),
        (
            "filled",
            "writes(out)",
            "set out^[k] = 8_u64;",
            "out^[last]",
            8,
        ),
        (
            "read_back",
            "writes(out)",
            "set total = total +wrap 1_u64;\n      set out^[k] = total;",
            "out^[last]",
            6,
        ),
        ("field", "reads(out.len)", "set one.x = 7_u64;", "one.x", 7),
        ("reset", "reads(out.len)", "set total = 9_u64;", "total", 9),
        (
            "record",
            "reads(out.len)",
            "set one = Cell(x: 7_u64, y: 1_u64);",
            "one.x",
            7,
        ),
        // Written in place through a reference the iteration forms, with no
        // `set` of the binding itself.
        (
            "referred",
            "reads(out.len)",
            "let named = &total;\n      set named^ = 9_u64;",
            "total",
            9,
        ),
        (
            "field_referred",
            "reads(out.len)",
            "let named = &one.x;\n      set named^ = 7_u64;",
            "one.x",
            7,
        ),
    ]);
    assert_eq!(
        status,
        Ok(Some(0)),
        "one bit for each wrong value: {splits:#?}"
    );
}
