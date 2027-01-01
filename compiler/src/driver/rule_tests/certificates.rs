//! [PAR-3] separation certificates of functions the checker decides: one inside another, in generic
//! functions, over ranges of one iteration, and beside accumulating accesses. The expected verdicts
//! follow from the rule: a certificate holds where, for any two distinct values of the binder in
//! the range, each pair of accesses with a write is disjoint or accumulates one cell in the loop
//! body itself, and one that does not hold rejects.

use super::requirement_subscripts::decided_of;
use super::{MAIN, span};

/// A certificate without steps.
const APART: &str = "apart(i, j) {
    }";

/// Checks each program, every instance of whose `probe` the checker decides: `None` where it is
/// accepted, and else the rule and the line of the loop, by its text, whose certificate is cited.
fn each(cases: &[(&str, String, Option<&str>)]) {
    let mut wrong = Vec::new();
    for (name, items, expected) in cases {
        let source = format!("{items}{MAIN}");
        match (decided_of(&source, "probe"), expected) {
            (Ok(()), None) => {}
            (Err(failure), Some(header)) => {
                let before = &source[..span(&failure).start];
                let cited = source[span(&failure)].starts_with("apart(");
                let loop_header = before
                    .lines()
                    .rev()
                    .map(str::trim)
                    .find(|line| line.contains(" in "));
                if failure.rule_id() != Some("PAR-3") || !cited || loop_header != Some(*header) {
                    wrong.push(format!("{name}: {failure}"));
                }
            }
            (verdict, _) => wrong.push(format!("{name}: {expected:?} and {verdict:?}")),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// A loop over the rows of `g` around one over a row's elements, which write
/// `g^[row][column]`, each with a certificate.
fn nested(row: &str, column: &str) -> String {
    format!(
        "fn probe(g: &[Array<u64, 8>]) -> result: unit writes(g) {{
  let count = g^.len;
  for (
    r in 0_u64..count,
    {APART}
  ) {{
    for (
      c in 0_u64..8_u64,
      apart(i, j) {{
      }}
    ) {{
      set g^[{row}][{column}] = c;
    }}
  }}
  return unit;
}}
"
    )
}

/// [PAR-3, DIAG-4] each of two certificates, one inside the other, is judged
/// on its own two iterations, and of two that fail the outer one is reported.
#[test]
fn a_certificate_inside_another_is_judged_on_its_own() {
    each(&[
        ("both hold", nested("r", "c"), None),
        (
            "the inner alone fails",
            nested("r", "0_u64"),
            Some("c in 0_u64..8_u64,"),
        ),
        (
            "the outer alone fails",
            nested("0_u64", "c"),
            Some("r in 0_u64..count,"),
        ),
        (
            "both fail",
            nested("0_u64", "0_u64"),
            Some("r in 0_u64..count,"),
        ),
    ]);
}

/// [PAR-3, FN-2] the certificate of a generic function is judged in each
/// instance, and in a function no call makes an instance of.
#[test]
fn a_certificate_of_a_generic_function_is_judged() {
    let filled = |at: &str| {
        format!(
            "fn probe<T: copy>(value: T, out: &[T]) -> result: unit writes(out) {{
  let count = out^.len;
  for (
    k in 0_u64..count,
    {APART}
  ) {{
    set out^[{at}] = value;
  }}
  return unit;
}}
"
        )
    };
    let sized = |at: &str| {
        format!(
            "fn probe<const n: u64>(out: &Array<u64, n>) -> result: unit writes(out) {{
  for (
    k in 0_u64..n,
    {APART}
  ) {{
    set out^[{at}] = k;
  }}
  return unit;
}}
"
        )
    };
    let made = "
fn make(numbers: &[u64], flags: &[Bool]) -> result: unit writes(numbers), writes(flags) {
  let yes = True();
  probe::<u64>(value: 1_u64, out: numbers);
  probe::<Bool>(value: yes, out: flags);
  return unit;
}
";
    let sizes = "
fn make(few: &Array<u64, 2>, many: &Array<u64, 5>) -> result: unit writes(few), writes(many) {
  probe::<2>(out: few);
  probe::<5>(out: many);
  return unit;
}
";
    let range = Some("k in 0_u64..count,");
    each(&[
        ("two types", format!("{}{made}", filled("k")), None),
        (
            "one cell at two types",
            format!("{}{made}", filled("0_u64")),
            range,
        ),
        ("one cell, no instance", filled("0_u64"), range),
        ("two sizes", format!("{}{sizes}", sized("k")), None),
        (
            "one cell at two sizes",
            format!("{}{sizes}", sized("0_u64")),
            Some("k in 0_u64..n,"),
        ),
    ]);
}

/// [PAR-3, DER-1] a range with no two distinct values owes no pair of
/// accesses, and an obligation whose facts are contradictory is proved.
#[test]
fn a_certificate_over_one_iteration_holds() {
    let source = |last: &str| {
        format!(
            "fn probe(out: &Array<u64, 4>) -> result: unit writes(out) {{
  for (
    k in 0_u64..{last},
    {APART}
  ) {{
    set out^[0_u64] = k;
  }}
  return unit;
}}
"
        )
    };
    each(&[
        ("one iteration", source("1_u64"), None),
        (
            "two iterations",
            source("2_u64"),
            Some("k in 0_u64..2_u64,"),
        ),
    ]);
}

/// [PAR-3, PAR-1] two accesses are disjoint when they are proved so whenever
/// both are made, under the conditions of the branches each iteration takes:
/// no two distinct iterations both write under `k == 1`.
#[test]
fn a_write_only_one_iteration_makes_is_apart() {
    let source = |tested: &str| {
        format!(
            "fn probe(out: &Array<u64, 4>) -> result: unit writes(out) {{
  for (
    k in 0_u64..4_u64,
    {APART}
  ) {{
    if {tested} {{
      set out^[0_u64] = k;
    }}
  }}
  return unit;
}}
"
        )
    };
    each(&[
        ("one iteration writes", source("k == 1_u64"), None),
        (
            "two iterations write",
            source("k <= 1_u64"),
            Some("k in 0_u64..4_u64,"),
        ),
    ]);
}

/// [PAR-3, PAR-4] a pair of accumulating accesses of one cell is no overlap a
/// certificate leaves, also where one iteration accumulates two places that
/// may be one cell; two rows and an accumulation in a callee's body are.
#[test]
fn a_certificate_counts_the_accumulations_of_its_own_body() {
    let source = |updates: &str| {
        format!(
            "fn add(cells: &Array<u64, 8>, at: u64) -> result: unit writes(cells) {{
  if at < 8_u64 {{
    set cells^[at] = cells^[at] +wrap 1_u64;
  }}
  return unit;
}}

fn probe(a: &[u64], b: &[u64], hist: &Array<u64, 8>) -> result: unit reads(a), reads(b), writes(hist) contract {{
  requires b^.len == a^.len;
}} {{
  let count = a^.len;
  for (
    k in 0_u64..count,
    {APART}
  ) {{
    let x = a^[k];
    let y = b^[k];
    if x < 8_u64 {{
      if y < 8_u64 {{
{updates}      }}
    }}
  }}
  return unit;
}}
"
        )
    };
    let first = "        set hist^[x] = hist^[x] +wrap 1_u64;\n";
    let range = Some("k in 0_u64..count,");
    each(&[
        (
            "one place",
            source(&format!("{first}        let unused = y;\n")),
            None,
        ),
        (
            "two places by one row",
            source(&format!(
                "{first}        set hist^[y] = hist^[y] +wrap 2_u64;\n"
            )),
            None,
        ),
        (
            "two rows",
            source(&format!(
                "{first}        set hist^[y] = hist^[y] *wrap 2_u64;\n"
            )),
            range,
        ),
        (
            "a callee's",
            source(&format!("{first}        add(cells: hist, at: y);\n")),
            range,
        ),
    ]);
}

/// [PAR-3, PAR-4] a read accumulates only where its value reaches nothing but
/// the cell's accumulating writes, so a certificate leaves the pair where the
/// value goes out through a copy a call reads by reference or a loop changes.
#[test]
fn a_certificate_leaves_a_read_whose_value_goes_out() {
    let source = |used: &str| {
        format!(
            "fn look(value: &u64) -> result: u64 reads(value) {{
  return value^;
}}

fn probe(hist: &Array<u64, 8>, out: &[u64]) -> result: unit writes(hist), writes(out) {{
  let count = out^.len;
  for (
    k in 0_u64..count,
    {APART}
  ) {{
    let seen = hist^[0_u64];
    set hist^[0_u64] = seen +wrap 1_u64;
{used}  }}
  return unit;
}}
"
        )
    };
    let range = Some("k in 0_u64..count,");
    each(&[
        ("not used", source("    set out^[k] = k;\n"), None),
        ("stored", source("    set out^[k] = seen;\n"), range),
    ]);
    each(&[
        (
            "read by a call",
            source("    let got = look(value: &seen);\n    set out^[k] = got;\n"),
            range,
        ),
        (
            "changed in a loop",
            source(
                "    for (m in 0_u64..2_u64) {\n      set seen = seen +wrap 1_u64;\n    }\n    set out^[k] = seen;\n",
            ),
            range,
        ),
    ]);
}

/// [PAR-3, PAR-1, DER-1] as `a_write_only_one_iteration_makes_is_apart`, where
/// the subscript is read from storage or is an inner loop's, and where the two
/// accesses are made under conditions that hold in one iteration alone and
/// another reads what it writes.
#[test]
fn accesses_of_one_iteration_alone_are_apart_at_any_subscript() {
    let source = |body: &str| {
        let row = if body.contains("a^[") {
            "reads(a), writes(out)"
        } else {
            "writes(out)"
        };
        format!(
            "fn probe(a: &Array<u64, 4>, out: &Array<u64, 4>) -> result: unit {row} {{
  for (
    k in 0_u64..4_u64,
    {APART}
  ) {{
{body}  }}
  return unit;
}}
"
        )
    };
    let read = |tested: &str| {
        source(&format!(
            "    if {tested} {{\n      let at = a^[k];\n      if at < 4_u64 {{\n        set out^[at] = k;\n      }}\n    }}\n"
        ))
    };
    let looped = |tested: &str| {
        source(&format!(
            "    if {tested} {{\n      for (m in 0_u64..4_u64) {{\n        set out^[m] = k;\n      }}\n    }}\n"
        ))
    };
    let beside = |tested: &str| {
        source(&format!(
            "    if {tested} {{\n      set out^[0_u64] = out^[1_u64];\n    }} else {{\n      let seen = out^[2_u64];\n    }}\n"
        ))
    };
    let range = Some("k in 0_u64..4_u64,");
    each(&[
        ("a subscript read, one iteration", read("k == 1_u64"), None),
        (
            "a subscript read, two iterations",
            read("k <= 1_u64"),
            range,
        ),
        ("an inner loop, one iteration", looped("k == 1_u64"), None),
        ("an inner loop, two iterations", looped("k <= 1_u64"), range),
        (
            "a read of another element, one iteration",
            beside("k == 1_u64"),
            None,
        ),
        (
            "a read of another element, two iterations",
            beside("k <= 1_u64"),
            range,
        ),
        (
            "a write the other iterations read",
            source(
                "    if k == 1_u64 {\n      set out^[0_u64] = k;\n    } else {\n      let seen = out^[0_u64];\n    }\n",
            ),
            range,
        ),
    ]);
}
