//! An element, a measure or an enum payload written directly as a subscript,
//! the payload named again below one, and a formal row that names an element.
//! Each program differs from an accepted neighbour in one step the
//! specification refuses: the value a subscript was read from is written, the
//! place is reached by another name, or the row names another element.
//! The verdicts come from the active specification's rules, named per test.

use crate::{SemanticOutcome, SemanticRule};

enum Want {
    Accepted,
    Rejected(SemanticRule),
}

use SemanticRule::{Eff2, Eff5, Fn4, Op4, Rel6, Ref1, Ref2};
use Want::{Accepted, Rejected};

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// Judges every program and reports all wrong verdicts at once.
fn judge(cases: &[(&str, Want, String)]) {
    let wrong = cases
        .iter()
        .filter_map(|(name, want, source)| {
            with_verdict(source, |outcome| {
                let right = match (want, outcome) {
                    (Accepted, SemanticOutcome::Complete(_)) => true,
                    (Rejected(rule), SemanticOutcome::SourceIssue { issue, .. }) => {
                        issue.rule() == *rule
                    }
                    _ => false,
                };
                let wanted = match want {
                    Accepted => "accepted".to_owned(),
                    Rejected(rule) => format!("{rule:?}"),
                };
                (!right).then(|| format!("{name}: want {wanted}, got {outcome:?}"))
            })
        })
        .collect::<Vec<_>>();
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

fn with_verdict<T>(source: &str, run: impl FnOnce(&SemanticOutcome) -> T) -> T {
    super::with_semantics(source.as_bytes(), |outcome| run(&outcome))
}

/// [REF-1, STATE-2, STATE-3] an arm's variant fact is about the element matched. It serves
/// the same subscript again only where every path from the match leaves the
/// element and the subscript's variable unwritten, by any name.
#[test]
fn a_payload_named_again_is_the_payload_matched() {
    let source = |row: &str, before: &str, body: &str| {
        format!(
            "enum Maybe {{
  Held(value: u64);
  Empty();
}}

fn bump(x: &u64, v: u64) -> result: unit writes(x) {{
  set x^ = v;
  return unit;
}}

fn wipe(v: &Slots<Maybe, 8>, i: u64) -> result: unit writes(v[i]) contract {{
  requires i < v^.len;
}} {{
  set v^[i] = Maybe::Empty();
  return unit;
}}

fn probe(values: &Slots<Maybe, 8>, at: u64, other: u64) -> result: u64 {row} contract {{
  requires at < values^.len;
  requires other < values^.len;
}} {{
{before}    Held(..) => {{
{body}    }}
    Empty() => {{
      return 0_u64;
    }}
  }}
}}
{MAIN}"
        )
    };
    judge(&[
        (
            "a call that writes another variable",
            Accepted,
            source(
                "reads(values)",
                r#"  let spare = 0_u64;
  match &values^[at] {
"#,
                r#"      bump(x: &spare, v: other);
      return values^[at].Held.value;
"#,
            ),
        ),
        (
            "another element matched inside",
            Accepted,
            source(
                "reads(values)",
                r#"  match &values^[at] {
"#,
                r#"      match &values^[other] {
        Held(..) => {
          return values^[at].Held.value +wrap values^[other].Held.value;
        }
        Empty() => {
          return values^[at].Held.value;
        }
      }
"#,
            ),
        ),
        (
            "the subscript written through a reference",
            Rejected(Ref1),
            source(
                "reads(values)",
                r#"  let p = &at;
  match &values^[at] {
"#,
                r#"      set p^ = other;
      return values^[at].Held.value;
"#,
            ),
        ),
        (
            "the subscript written by a call",
            Rejected(Ref1),
            source(
                "reads(values)",
                r#"  match &values^[at] {
"#,
                r#"      bump(x: &at, v: other);
      return values^[at].Held.value;
"#,
            ),
        ),
        (
            "the subscript written before a break",
            Rejected(Ref1),
            source(
                "reads(values)",
                r#"  match &values^[at] {
"#,
                r#"      for @rounds (round in 0_u64..3_u64) {
        if other < at {
          set at = other;
          break;
        }
      }
      return values^[at].Held.value;
"#,
            ),
        ),
        (
            "the subscript written on an outer backedge",
            Rejected(Ref1),
            source(
                "reads(values)",
                r#"  match &values^[at] {
"#,
                r#"      let total = 0_u64;
      for @outer (i in 0_u64..3_u64) {
        for @inner (j in 0_u64..3_u64) {
          set total = total +wrap values^[at].Held.value;
        }
        if i == 1_u64 {
          set at = other;
          continue;
        }
      }
      return total;
"#,
            ),
        ),
        (
            "the subscript written in an inner arm",
            Rejected(Ref1),
            source(
                "reads(values)",
                r#"  match &values^[at] {
"#,
                r#"      match &values^[other] {
        Held(..) => {
          set at = other;
        }
        Empty() => {
        }
      }
      return values^[at].Held.value;
"#,
            ),
        ),
        (
            "the element replaced",
            Rejected(Ref1),
            source(
                "writes(values)",
                r#"  match &values^[at] {
"#,
                r#"      set values^[at] = Maybe::Empty();
      return values^[at].Held.value;
"#,
            ),
        ),
        (
            "an element replaced by a call",
            Rejected(Ref1),
            source(
                "writes(values)",
                r#"  match &values^[at] {
"#,
                r#"      wipe(v: values, i: other);
      return values^[at].Held.value;
"#,
            ),
        ),
        (
            "an element removed",
            Rejected(Ref1),
            source(
                "writes(values)",
                r#"  match &values^[at] {
"#,
                r#"      let gone = remove_at(window: values, index: other);
      if at < values^.len {
        return values^[at].Held.value;
      }
      return 0_u64;
"#,
            ),
        ),
        (
            "a reference formed before the subscript was written",
            Rejected(Ref1),
            source(
                "reads(values)",
                r#"  let r = &values^[at];
  set at = other;
  match &r^ {
"#,
                r#"      return values^[at].Held.value;
"#,
            ),
        ),
        (
            "a subscript written on one path to the match",
            Rejected(Ref1),
            source(
                "reads(values)",
                r#"  let r = &values^[at];
  if other < at {
    set at = other;
  }
  match &r^ {
"#,
                r#"      return values^[at].Held.value;
"#,
            ),
        ),
        (
            "a reference to either element",
            Rejected(Ref1),
            source(
                "reads(values)",
                r#"  let r = &values^[at];
  if other < at {
    set r = &values^[other];
  }
  match &r^ {
"#,
                r#"      return values^[at].Held.value;
"#,
            ),
        ),
    ]);
}

/// [REF-1, STATE-2] the same where the subscript is a field reached through a
/// reference variable: a write of the sibling field keeps the fact, and a write
/// of the field or of the variable ends it.
#[test]
fn a_payload_below_a_field_subscript_follows_the_field() {
    let source = |row: &str, body: &str| {
        format!(
            "enum Maybe {{
  Held(value: u64);
  Empty();
}}

struct Cursor {{
  at: u64;
  other: u64;
}}

fn probe(values: &Slots<Maybe, 8>, c: &Cursor, d: &Cursor) -> result: u64 reads(values), {row} contract {{
  requires c^.at < values^.len;
  requires d^.at < values^.len;
}} {{
  let q = &c^;
  match &values^[q^.at] {{
    Held(..) => {{
{body}    }}
    Empty() => {{
      return 0_u64;
    }}
  }}
}}
{MAIN}"
        )
    };
    judge(&[
        (
            "nothing written",
            Accepted,
            source(
                "reads(c)",
                r#"      return values^[q^.at].Held.value;
"#,
            ),
        ),
        (
            "the sibling field written",
            Accepted,
            source(
                "writes(c)",
                r#"      set c^.other = 1_u64;
      return values^[q^.at].Held.value;
"#,
            ),
        ),
        (
            "the field written through its other name",
            Rejected(Ref1),
            source(
                "writes(c)",
                r#"      set c^.at = 1_u64;
      if q^.at < values^.len {
        return values^[q^.at].Held.value;
      }
      return 0_u64;
"#,
            ),
        ),
        (
            "the whole struct written",
            Rejected(Ref1),
            source(
                "writes(c)",
                r#"      set c^ = Cursor(at: 0_u64, other: 0_u64);
      if q^.at < values^.len {
        return values^[q^.at].Held.value;
      }
      return 0_u64;
"#,
            ),
        ),
        (
            "the variable moved to another struct",
            Rejected(Ref1),
            source(
                "reads(c), reads(d)",
                r#"      set q = &d^;
      return values^[q^.at].Held.value;
"#,
            ),
        ),
    ]);
}

/// [STATE-3, OP-4, REF-2] a row selected by an element or a length may be any row:
/// shortening it ends what was known of every other row, and every reference
/// into one.
#[test]
fn a_row_selected_by_a_read_value_may_be_any_row() {
    let source = |kind: &str, bound: &str, at: &str, body: &str| {
        format!(
            "fn probe(ids: &{kind}, rows: &Slots<Slots<u64, 4>, 16>, j: u64, k: u64) -> result: u64 reads(ids), writes(rows) contract {{
{bound}  requires j < rows^.len;
}} {{
{body}  return 0_u64;
}}
{MAIN}",
            body = body.replace("AT", at),
        )
    };
    judge(&[
        (
            "element: a row cleared",
            Rejected(Op4),
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < rows^.len;
"#,
                "ids^[k]",
                r#"  if 0_u64 < rows^[j].len {
    clear(window: &rows^[AT]);
    return rows^[j][0_u64];
  }
"#,
            ),
        ),
        (
            "element: a row shortened through a reference",
            Rejected(Op4),
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < rows^.len;
"#,
                "ids^[k]",
                r#"  let row = &rows^[AT];
  if 0_u64 < rows^[j].len {
    if 0_u64 < row^.len {
      let last = take_back(window: row);
      return rows^[j][0_u64];
    }
  }
"#,
            ),
        ),
        (
            "element: an element reference into a cleared row",
            Rejected(Ref2),
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < rows^.len;
"#,
                "ids^[k]",
                r#"  if 0_u64 < rows^[j].len {
    let kept = &rows^[j][0_u64];
    clear(window: &rows^[AT]);
    return kept^;
  }
"#,
            ),
        ),
        (
            "element: the row itself removed",
            Rejected(Ref2),
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < rows^.len;
"#,
                "ids^[k]",
                r#"  let row = &rows^[AT];
  let gone = take_back(window: rows);
  return row^.len;
"#,
            ),
        ),
        (
            "element: another row cleared after a bound on a constant row",
            Rejected(Op4),
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < rows^.len;
"#,
                "ids^[k]",
                r#"  if 0_u64 < rows^[0_u64].len {
    clear(window: &rows^[AT]);
    return rows^[0_u64][0_u64];
  }
"#,
            ),
        ),
        (
            "length: a row cleared",
            Rejected(Op4),
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < rows^.len;
"#,
                "ids^.len",
                r#"  if 0_u64 < rows^[j].len {
    clear(window: &rows^[AT]);
    return rows^[j][0_u64];
  }
"#,
            ),
        ),
        (
            "length: a row shortened through a reference",
            Rejected(Op4),
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < rows^.len;
"#,
                "ids^.len",
                r#"  let row = &rows^[AT];
  if 0_u64 < rows^[j].len {
    if 0_u64 < row^.len {
      let last = take_back(window: row);
      return rows^[j][0_u64];
    }
  }
"#,
            ),
        ),
        (
            "length: an element reference into a cleared row",
            Rejected(Ref2),
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < rows^.len;
"#,
                "ids^.len",
                r#"  if 0_u64 < rows^[j].len {
    let kept = &rows^[j][0_u64];
    clear(window: &rows^[AT]);
    return kept^;
  }
"#,
            ),
        ),
        (
            "length: the row itself removed",
            Rejected(Ref2),
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < rows^.len;
"#,
                "ids^.len",
                r#"  let row = &rows^[AT];
  let gone = take_back(window: rows);
  return row^.len;
"#,
            ),
        ),
        (
            "length: another row cleared after a bound on a constant row",
            Rejected(Op4),
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < rows^.len;
"#,
                "ids^.len",
                r#"  if 0_u64 < rows^[0_u64].len {
    clear(window: &rows^[AT]);
    return rows^[0_u64][0_u64];
  }
"#,
            ),
        ),
    ]);
}

/// [OP-4, SET-1, REF-1, OWN-7] a subscript's value is the one its place holds
/// where it is evaluated, after the right-hand side of a `set`. A reference or a
/// range keeps the value it was formed with, so a later value separates
/// nothing.
#[test]
fn a_subscript_is_the_value_its_place_holds_at_its_evaluation() {
    let source = |params: &str, row: &str, bounds: &str, body: &str| {
        format!(
            "fn two(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {{
  set a^ = 1_u64;
  set b^ = 2_u64;
  return unit;
}}

fn both(a: &[u64], b: &[u64]) -> result: unit writes(a), writes(b) {{
  if 0_u64 < a^.len {{
    set a^[0_u64] = 1_u64;
  }}
  if 0_u64 < b^.len {{
    set b^[0_u64] = 2_u64;
  }}
  return unit;
}}

fn replaced(ids: &[u64], k: u64) -> result: u64 writes(ids) contract {{
  requires k < ids^.len;
}} {{
  set ids^[k] = 9_u64;
  return 1_u64;
}}

fn grown(w: &Slots<u64, 8>) -> result: u64 writes(w) contract {{
  requires w^.len < w^.cap;
}} {{
  place_back(window: w, value: 1_u64);
  return 1_u64;
}}

fn probe({params}, xs: &[u64], j: u64, k: u64) -> result: unit {row}, writes(xs) contract {{
{bounds}}} {{
{body}  return unit;
}}
{MAIN}"
        )
    };
    judge(&[
        (
            "the element replaced by the right-hand side",
            Rejected(Op4),
            source(
                "ids: &[u64]",
                "writes(ids)",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < xs^.len;
"#,
                r#"  set xs^[ids^[k]] = replaced(ids: ids, k: k);
"#,
            ),
        ),
        (
            "the length grown by the right-hand side",
            Rejected(Op4),
            source(
                "w: &Slots<u64, 8>",
                "writes(w)",
                r#"  requires w^.len < xs^.len;
  requires j < xs^.len;
  requires 0_u64 < w^.len;
  requires w^.len < w^.cap;
"#,
                r#"  set xs^[w^.len] = grown(w: w);
"#,
            ),
        ),
        (
            "two elements that may be equal",
            Rejected(Eff5),
            source(
                "ids: &[u64]",
                "reads(ids)",
                r#"  requires 2_u64 <= ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < xs^.len;
"#,
                r#"  two(a: &xs^[ids^[0_u64]], b: &xs^[ids^[1_u64]]);
"#,
            ),
        ),
        (
            "a length and an index that may be equal",
            Rejected(Eff5),
            source(
                "w: &Slots<u64, 8>",
                "reads(w)",
                r#"  requires w^.len < xs^.len;
  requires j <= w^.len;
"#,
                r#"  two(a: &xs^[w^.len], b: &xs^[j]);
"#,
            ),
        ),
        (
            "an index below the grown length",
            Rejected(Eff5),
            source(
                "w: &Slots<u64, 8>",
                "writes(w)",
                r#"  requires w^.len < xs^.len;
  requires j < xs^.len;
  requires 0_u64 < w^.len;
  requires w^.len < w^.cap;
"#,
                r#"  let a = &xs^[w^.len];
  place_back(window: w, value: 1_u64);
  if j < w^.len {
    two(a: a, b: &xs^[j]);
  }
"#,
            ),
        ),
        (
            "ranges that meet at one length",
            Accepted,
            source(
                "w: &Slots<u64, 8>",
                "reads(w)",
                r#"  requires w^.len < xs^.len;
  requires j < xs^.len;
  requires 0_u64 < w^.len;
  requires w^.len < w^.cap;
"#,
                r#"  both(a: &xs^[0_u64..w^.len], b: &xs^[w^.len..xs^.len]);
"#,
            ),
        ),
        (
            "ranges that met before the length shrank",
            Rejected(Eff5),
            source(
                "w: &Slots<u64, 8>",
                "writes(w)",
                r#"  requires w^.len < xs^.len;
  requires j < xs^.len;
  requires 0_u64 < w^.len;
  requires w^.len < w^.cap;
"#,
                r#"  let a = &xs^[0_u64..w^.len];
  let last = take_back(window: w);
  both(a: a, b: &xs^[w^.len..xs^.len]);
"#,
            ),
        ),
        (
            "ranges that meet at a length of an earlier round",
            Rejected(Eff5),
            source(
                "w: &Slots<u64, 8>",
                "writes(w)",
                r#"  requires w^.len < xs^.len;
  requires j < xs^.len;
  requires 0_u64 < w^.len;
  requires w^.len < w^.cap;
"#,
                r#"  let a = &xs^[0_u64..0_u64];
  for @rounds (round in 0_u64..2_u64) {
    if w^.len < xs^.len {
      let b = &xs^[w^.len..xs^.len];
      both(a: a, b: b);
      set a = &xs^[0_u64..w^.len];
    }
    if 0_u64 < w^.len {
      let last = take_back(window: w);
    }
  }
"#,
            ),
        ),
    ]);
}

/// [STATE-1, STATE-3, OP-4, OWN-7] a payload written as a subscript is one value
/// until the payload is written, under its own name, through the arm's binder,
/// by a call or with the whole enum. Its bound and its separations end there.
/// The second match establishes the variant again, so that only they are missing.
#[test]
fn a_payload_subscript_is_one_value_until_the_payload_is_written() {
    let source = |row: &str, body: &str| {
        format!(
            "enum Maybe {{
  Held(value: u64);
  Empty();
}}

fn two(a: &u64, b: &u64) -> result: unit writes(a), writes(b) {{
  set a^ = 1_u64;
  set b^ = 2_u64;
  return unit;
}}

fn bump(x: &u64, v: u64) -> result: unit writes(x) {{
  set x^ = v;
  return unit;
}}

fn probe(c: &Maybe, xs: &[u64], j: u64) -> result: unit {row}, writes(xs) contract {{
  requires j < xs^.len;
}} {{
  match &c^ {{
    Held(value: at) => {{
      if c^.Held.value < xs^.len {{
{body}      }}
      return unit;
    }}
    Empty() => {{
      return unit;
    }}
  }}
}}
{MAIN}"
        )
    };
    judge(&[
        (
            "separated by its comparison",
            Accepted,
            source(
                "reads(c)",
                r#"        if j < c^.Held.value {
          two(a: &xs^[c^.Held.value], b: &xs^[j]);
        }
"#,
            ),
        ),
        (
            "its bound kept past another write",
            Accepted,
            source(
                "reads(c)",
                r#"        set xs^[j] = 7_u64;
        set xs^[c^.Held.value] = 0_u64;
"#,
            ),
        ),
        (
            "its bound read through the binder",
            Accepted,
            source(
                "reads(c)",
                r#"        set xs^[at^] = 0_u64;
"#,
            ),
        ),
        (
            "not compared",
            Rejected(Eff5),
            source(
                "reads(c)",
                r#"        two(a: &xs^[c^.Held.value], b: &xs^[j]);
"#,
            ),
        ),
        (
            "compared after a write",
            Rejected(Eff5),
            source(
                "writes(c)",
                r#"        let a = &xs^[c^.Held.value];
        set c^.Held.value = 7_u64;
        match &c^ {
          Held(value: again) => {
            if j < c^.Held.value {
              two(a: a, b: &xs^[j]);
            }
          }
          Empty() => {
          }
        }
"#,
            ),
        ),
        (
            "compared after a write through the binder",
            Rejected(Eff5),
            source(
                "writes(c)",
                r#"        let a = &xs^[c^.Held.value];
        set at^ = 7_u64;
        match &c^ {
          Held(value: again) => {
            if j < c^.Held.value {
              two(a: a, b: &xs^[j]);
            }
          }
          Empty() => {
          }
        }
"#,
            ),
        ),
        (
            "bounded before a write",
            Rejected(Op4),
            source(
                "writes(c)",
                r#"        set c^.Held.value = 7_u64;
        match &c^ {
          Held(value: again) => {
            set xs^[c^.Held.value] = 0_u64;
          }
          Empty() => {
          }
        }
"#,
            ),
        ),
        (
            "bounded before a write through the binder",
            Rejected(Op4),
            source(
                "writes(c)",
                r#"        set at^ = 7_u64;
        match &c^ {
          Held(value: again) => {
            set xs^[c^.Held.value] = 0_u64;
          }
          Empty() => {
          }
        }
"#,
            ),
        ),
        (
            "bounded before a call that writes it",
            Rejected(Op4),
            source(
                "writes(c)",
                r#"        bump(x: at, v: 9_u64);
        match &c^ {
          Held(value: again) => {
            set xs^[c^.Held.value] = 0_u64;
          }
          Empty() => {
          }
        }
"#,
            ),
        ),
        (
            "bounded before the enum is replaced",
            Rejected(Op4),
            source(
                "writes(c)",
                r#"        set c^ = Maybe::Held(value: 9_u64);
        match &c^ {
          Held(value: again) => {
            set xs^[c^.Held.value] = 0_u64;
          }
          Empty() => {
          }
        }
"#,
            ),
        ),
        (
            "bounded before a write on one path",
            Rejected(Op4),
            source(
                "writes(c)",
                r#"        if j == 0_u64 {
          set c^.Held.value = 9_u64;
        }
        match &c^ {
          Held(value: again) => {
            set xs^[c^.Held.value] = 0_u64;
          }
          Empty() => {
          }
        }
"#,
            ),
        ),
        (
            "bounded before a loop that writes it",
            Rejected(Op4),
            source(
                "writes(c)",
                r#"        for @rounds (round in 0_u64..2_u64) {
          match &c^ {
            Held(value: again) => {
              set xs^[c^.Held.value] = 0_u64;
              set c^.Held.value = 9_u64;
            }
            Empty() => {
            }
          }
        }
"#,
            ),
        ),
    ]);
}

/// [DER-1] a write at an element or a length subscript reaches a fact over every
/// element: it holds after a value it admits and not after another.
#[test]
fn a_write_at_a_read_value_reaches_a_fact_over_every_element() {
    let source = |kind: &str, bound: &str, body: &str| {
        format!(
            "fn need(xs: &[u64]) -> result: unit pure contract {{
  requires forall low(x in 0_u64..xs^.len): xs^[x] < 4_u64;
}} {{
  return unit;
}}

fn probe(ids: &{kind}, xs: &[u64], k: u64) -> result: unit reads(ids), writes(xs) contract {{
{bound}  requires forall low(x in 0_u64..xs^.len): xs^[x] < 4_u64;
}} {{
{body}  need(xs: xs);
  return unit;
}}
{MAIN}"
        )
    };
    judge(&[
        (
            "element: a value the fact admits",
            Accepted,
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < xs^.len;
"#,
                r#"  set xs^[ids^[k]] = 3_u64;
"#,
            ),
        ),
        (
            "element: a value it does not",
            Rejected(Rel6),
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < xs^.len;
"#,
                r#"  set xs^[ids^[k]] = 9_u64;
"#,
            ),
        ),
        (
            "element: a value it does not, through a reference",
            Rejected(Rel6),
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < xs^.len;
"#,
                r#"  let one = &xs^[ids^[k]];
  set one^ = 9_u64;
"#,
            ),
        ),
        (
            "length: a value the fact admits",
            Accepted,
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < xs^.len;
"#,
                r#"  set xs^[ids^.len] = 3_u64;
"#,
            ),
        ),
        (
            "length: a value it does not",
            Rejected(Rel6),
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < xs^.len;
"#,
                r#"  set xs^[ids^.len] = 9_u64;
"#,
            ),
        ),
        (
            "length: a value it does not, through a reference",
            Rejected(Rel6),
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < xs^.len;
"#,
                r#"  let one = &xs^[ids^.len];
  set one^ = 9_u64;
"#,
            ),
        ),
    ]);
}

/// [EFF-2] a subscript that is read counts as a read of its source, and the
/// element it selects is no element a row names by another value.
#[test]
fn a_row_covers_the_source_of_a_subscript() {
    let source = |kind: &str, bound: &str, row: &str, at: &str| {
        format!(
            "fn probe(ids: &{kind}, xs: &Slots<Array<u64, 2>, 4>, k: u64) -> result: u64 {row} contract {{
  requires k < xs^.len;
{bound}}} {{
  let r = &xs^[{at}];
  return r^[0_u64];
}}
{MAIN}"
        )
    };
    judge(&[
        (
            "element: both read",
            Accepted,
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < xs^.len;
"#,
                "reads(ids), reads(xs)",
                "ids^[k]",
            ),
        ),
        (
            "element: the source left out",
            Rejected(Eff2),
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < xs^.len;
"#,
                "reads(xs)",
                "ids^[k]",
            ),
        ),
        (
            "element: only element k",
            Rejected(Eff2),
            source(
                "[u64]",
                r#"  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < xs^.len;
"#,
                "reads(ids), reads(xs[k])",
                "ids^[k]",
            ),
        ),
        (
            "length: both read",
            Accepted,
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < xs^.len;
"#,
                "reads(ids), reads(xs)",
                "ids^.len",
            ),
        ),
        (
            "length: the source left out",
            Rejected(Eff2),
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < xs^.len;
"#,
                "reads(xs)",
                "ids^.len",
            ),
        ),
        (
            "length: only element k",
            Rejected(Eff2),
            source(
                "Slots<u64, 8>",
                r#"  requires ids^.len < xs^.len;
"#,
                "reads(ids), reads(xs[k])",
                "ids^.len",
            ),
        ),
    ]);
}

/// [FN-4] a formal row's range names the actual's parameters by position: the
/// same range is covered, a range over another parameter is not, and a narrower
/// row does not cover a wider one. (The index forms are conformance cases.)
#[test]
fn a_formal_range_row_is_matched_by_position() {
    let source = |actual: &str, formal: &str| {
        format!(
            "fn touch(part: &[u64]) -> result: unit writes(part) {{
  if 0_u64 < part^.len {{
    set part^[0_u64] = 0_u64;
  }}
  return unit;
}}

fn given(xs: &[u64], lo: u64, hi: u64) -> result: unit writes(xs{actual}) contract {{
  requires lo <= hi;
  requires hi < xs^.len;
}} {{
  touch(part: &xs^{part});
  return unit;
}}

fn apply<fn act(items: &[u64], x: u64, y: u64) -> result: unit writes(items{formal}) contract {{
  requires x <= y;
  requires y < items^.len;
}}>(items: &[u64]) -> result: unit writes(items) contract {{
  requires 2_u64 <= items^.len;
}} {{
  act(items: items, x: 0_u64, y: 1_u64);
  return unit;
}}

fn probe(xs: &[u64]) -> result: unit writes(xs) contract {{
  requires 2_u64 <= xs^.len;
}} {{
  apply::<fn given>(items: xs);
  return unit;
}}
{MAIN}",
            part = if actual.is_empty() {
                "[lo..hi]"
            } else {
                actual
            },
        )
    };
    judge(&[
        ("the same range", Accepted, source("[lo..hi]", "[x..y]")),
        ("a range the whole covers", Accepted, source("[lo..hi]", "")),
        (
            "a range from another parameter",
            Rejected(Fn4),
            source("[lo..hi]", "[y..y]"),
        ),
        (
            "an empty range at the start",
            Rejected(Fn4),
            source("[lo..hi]", "[x..x]"),
        ),
        (
            "one element for a range",
            Rejected(Fn4),
            source("[lo..hi]", "[x]"),
        ),
    ]);
}

/// [EFF-5, FN-4] a call through a function formal writes the element its argument
/// selects: it may read another element beside it, and not one that may be it.
#[test]
fn a_call_through_a_formal_writes_the_element_its_argument_selects() {
    let source = |bound: &str, slot: &str| {
        format!(
            "fn apply<fn act(items: &[u64], seen: &u64, slot: u64) -> result: unit reads(seen), writes(items[slot]) contract {{
  requires slot < items^.len;
}}>(items: &[u64], at: u64) -> result: unit writes(items) contract {{
  requires 2_u64 <= items^.len;
  requires at < items^.len;
{bound}}} {{
  act(items: items, seen: &items^[0_u64], slot: {slot});
  return unit;
}}
{MAIN}"
        )
    };
    judge(&[
        ("apart by a constant", Accepted, source("", "1_u64")),
        (
            "apart by a requirement",
            Accepted,
            source(
                r#"  requires 0_u64 < at;
"#,
                "at",
            ),
        ),
        ("maybe the same", Rejected(Eff5), source("", "at")),
        ("the same", Rejected(Eff5), source("", "0_u64")),
    ]);
}

/// [OP-4] a form the compiler does not judge yet hides no violation of the same
/// function: the bound it can judge is still reported, on either side.
#[test]
fn an_unjudged_goal_hides_no_unproved_bound() {
    let source = |before: &str, after: &str| {
        format!(
            "fn probe(ids: &[u64], rows: &Slots<Array<u64, 4>, 16>, k: u64, z: u64) -> result: u64 reads(ids), reads(rows) contract {{
  requires k < ids^.len;
  requires forall small(x in 0_u64..ids^.len): ids^[x] < rows^.len;
}} {{
{before}  let part = &rows^[ids^[k]][1_u64..3_u64];
  let first = part^[0_u64];
{after}}}
{MAIN}"
        )
    };
    judge(&[
        (
            "before",
            Rejected(Op4),
            source(
                r#"  let wild = ids^[z];
"#,
                r#"  return wild +wrap first;
"#,
            ),
        ),
        (
            "after",
            Rejected(Op4),
            source(
                "",
                r#"  let wild = ids^[z];
  return wild +wrap first;
"#,
            ),
        ),
    ]);
}

/// [REF-1, OWN-7, STATE-3] Check the arm fact against every destination
/// of a write through a rebound reference, then read via the second run.
#[test]
fn joined_writes_beside_a_payload_selected_through_all() {
    let source = |index: u64| {
        format!(
            "enum Maybe {{
  Held(value: u64);
  Empty();
}}

fn probe(s: &Segments<Maybe>, choose: Bool) -> result: u64 writes(s) {{
  let a = &s^.all;
  let b = &s^.all;
  if a^.len <= 1_u64 {{
    return 0_u64;
  }}
  if b^.len <= 2_u64 {{
    return 0_u64;
  }}
  let dest = &a^[1_u64];
  if choose {{
    set dest = &b^[{index}_u64];
  }}
  match &a^[0_u64] {{
    Held(..) => {{
      set dest^ = Maybe::Empty();
      return b^[0_u64].Held.value;
    }}
    Empty() => {{
      return 0_u64;
    }}
  }}
}}
{MAIN}"
        )
    };
    judge(&[
        ("one destination replaces the enum", Rejected(Ref1), source(0)),
        ("both destinations miss the enum", Accepted, source(2)),
    ]);
}

/// [EFF-5, OWN-7, REF-4] Subscripts below slices are relative to their
/// own starts. Only equal slices let the unequal subscripts separate.
#[test]
fn window_arguments_below_slices_of_two_all_selections() {
    let source = |start: u64| {
        format!(
            "fn both(a: &Slots<u64, 4>, b: &Slots<u64, 4>) -> result: unit writes(a.last), writes(a.len), writes(b.last), writes(b.len) {{
  if 0_u64 < a^.len {{
    let one = take_back(window: a);
  }}
  if 0_u64 < b^.len {{
    let two = take_back(window: b);
  }}
  return unit;
}}

fn probe(s: &Segments<Slots<u64, 4>>) -> result: unit writes(s) {{
  let a = &s^.all;
  let b = &s^.all;
  if a^.len <= 1_u64 {{
    return unit;
  }}
  if b^.len <= 1_u64 {{
    return unit;
  }}
  let left = &a^[0_u64..2_u64];
  let right = &b^[{start}_u64..2_u64];
  return both(a: &left^[1_u64], b: &right^[0_u64]);
}}
{MAIN}"
        )
    };
    judge(&[
        ("same window at different offsets", Rejected(Eff5), source(1)),
        ("different windows in equal slices", Accepted, source(0)),
    ]);
}
