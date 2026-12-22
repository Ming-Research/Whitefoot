//! [REF-1] What reaches a loop's header, as the description of a rebound
//! holder there. The expected verdicts are read from REF-1, REF-2 and the
//! structural control graph [FN-1], not from the checker.

use std::sync::mpsc;
use std::time::Duration;

use crate::{SemanticOutcome, SemanticRule};

use super::{assert_accepts, assert_rule_at, with_semantics};

const MAIN: &str = "
fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

/// `x` enters the loop on `e`. Each iteration writes through `x` and then
/// runs `body`, which rebinds `x`. `n` names a part of the box at `z.inner`,
/// which the write replaces exactly where the header holds `x` on `z`.
///
/// `row` declares the access of `z`: a write through a holder on `z` needs
/// `writes(z)`, and the read of `n` alone needs `reads(z)`.
fn carried_program(row: &str, body: &str) -> Vec<u8> {
    format!(
        "struct Part {{
  inner: Box<u64>;
  tag: u64;
}}

fn probe(e: &Part, z: &Part, c: u64) -> result: u64 {row} {{
  let n = &z^.inner.inner;
  let x = &e^.inner;
  for @outer (i in 0_u64..2_u64) {{
    set x^ = box_new::<u64>(value: 5_u64);
{body}  }}
  return n^;
}}
{MAIN}"
    )
    .into_bytes()
}

/// [REF-1, REF-2] a rebinding to `z` with a path to the header on which `x`
/// is not rebound again is one of the header's locations, whichever
/// statement that path passes: dropping it would accept a read of a box that
/// was replaced.
#[test]
fn a_rebinding_some_path_carries_is_a_location_of_the_header() {
    for body in [
        "    set x = &z^.inner;
    if c == 0_u64 {
      continue;
    }
    set x = &e^.inner;
",
        "    set x = &z^.inner;
    if c == 0_u64 {
      set x = &e^.inner;
    }
",
        "    if c == 0_u64 {
      set x = &z^.inner;
    } else {
      set x = &e^.inner;
    }
",
        "    set x = &z^.inner;
    for (j in 0_u64..2_u64) {
      set x = &e^.inner;
    }
",
        "    set x = &z^.inner;
    loop {
      if c == 0_u64 {
        break;
      }
      set x = &e^.inner;
    }
",
        "    set x = &z^.inner;
    for (j in 0_u64..2_u64) {
      if c == j {
        continue @outer;
      }
    }
    set x = &e^.inner;
",
        "    for (j in 0_u64..2_u64) {
      set x = &z^.inner;
      if c == j {
        continue @outer;
      }
      set x = &e^.inner;
    }
    set x = &e^.inner;
",
        "    for (j in 0_u64..2_u64) {
      set x = &e^.inner;
      if c == j {
        set x = &z^.inner;
        break;
      }
    }
",
        "    set x = &z^.inner;
    let v = if c == 0_u64 {
      continue;
    } else {
      give 1_u64;
    }
    set x = &e^.inner;
",
        "    let w = &z^.inner;
    set x = &e^.inner;
    set x = w;
",
        "    loop {
      set x = &z^.inner;
      break;
    }
",
        "    loop @middle {
      loop {
        set x = &z^.inner;
        break @middle;
      }
    }
",
        "    loop {
      let v = if c == 0_u64 {
        set x = &z^.inner;
        break;
      } else {
        give 1_u64;
      }
      set x = &e^.inner;
    }
",
    ] {
        println!("{body}");
        assert_rule_at(
            &carried_program("writes(e), writes(z)", body),
            SemanticRule::Ref2,
            "n^",
        );
    }
}

/// [REF-1] a rebinding that every path to the header replaces is no location
/// of the header, so the write reaches `e` alone.
#[test]
fn a_rebinding_every_path_replaces_is_no_location_of_the_header() {
    for body in [
        "    set x = &z^.inner;
    set x = &e^.inner;
",
        "    if c == 0_u64 {
      set x = &z^.inner;
    }
    set x = &e^.inner;
",
        "    set x = &z^.inner;
    if c == 0_u64 {
      set x = &e^.inner;
      continue;
    }
    set x = &e^.inner;
",
        "    for (j in 0_u64..2_u64) {
      set x = &z^.inner;
    }
    set x = &e^.inner;
",
        "    for (j in 0_u64..2_u64) {
      if c == j {
        set x = &z^.inner;
        break;
      }
    }
    set x = &e^.inner;
",
        "    set x = &z^.inner;
    loop {
      set x = &e^.inner;
      break;
    }
",
    ] {
        println!("{body}");
        assert_accepts(&carried_program("reads(z), writes(e)", body));
    }
}

/// [REF-1, FN-1] control leaves an ordinary loop only through a `break`, so a
/// rebinding that the body replaces before its `break` is not carried past the
/// loop: `y` is no location of the header, and a read and a write through `x`
/// are both accepted.
#[test]
fn a_rebinding_replaced_before_a_break_is_judged_alike_for_a_read_and_a_write() {
    let verdict = |use_of_x: &str| {
        let source = format!(
            "fn probe(e: &u64) -> result: u64 writes(e) {{
  let total = 0_u64;
  let x = &e^;
  for (i in 0_u64..2_u64) {{
    {use_of_x}
    let y = 5_u64;
    set x = &y;
    loop {{
      set x = &e^;
      break;
    }}
  }}
  set e^ = total;
  return total;
}}
{MAIN}"
        );
        with_semantics(source.as_bytes(), |outcome| match outcome {
            SemanticOutcome::Complete(_) => None,
            SemanticOutcome::SourceIssue { issue, .. } => Some(issue.rule()),
            other => panic!("expected a verdict, got {other:?}"),
        })
    };
    for use_of_x in ["set total = x^;", "set x^ = 1_u64;"] {
        assert_eq!(verdict(use_of_x), None, "{use_of_x}");
    }
}

/// [REF-1] "the procedure runs to completion without a pass count": the inner
/// header takes `x` on `y`, a local of the inner body that is not live there,
/// both from the outer header, as a cover, and from its own backedge. `y.len`
/// is readonly. `x` is formed again before its next use, so the program is
/// accepted. `y[1_u64]`, which is not readonly, is the control. A walk that
/// never settles fails after the time limit.
#[test]
fn a_header_with_a_readonly_location_of_a_dead_local_settles() {
    for location in ["y[1_u64]", "y.len"] {
        assert_settles(location);
    }
}

fn assert_settles(location: &str) {
    let source = format!(
        "fn probe(e: &u64, c: u64) -> result: u64 reads(e) {{
  let x = &e^;
  for (i in 0_u64..2_u64) {{
    for (j in 0_u64..2_u64) {{
      let y = array_filled::<u64, 2>(value: 1_u64);
      if c == j {{
        set x = &y[0_u64];
        break;
      }}
      set x = &{location};
    }}
  }}
  set x = &e^;
  return x^;
}}
{MAIN}"
    )
    .into_bytes();
    let (done, settled) = mpsc::channel();
    let check = std::thread::Builder::new()
        .stack_size(16 << 20)
        .spawn(move || {
            assert_accepts(&source);
            let _ = done.send(());
        })
        .expect("a thread for the check");
    match settled.recv_timeout(Duration::from_secs(8)) {
        Err(mpsc::RecvTimeoutError::Timeout) => {
            panic!("{location}: the header descriptions do not settle")
        }
        _ => check.join().expect("the program is accepted"),
    }
}

/// [REF-1] the outer header describes `x` with a location of `y`, which is
/// not live there, and the inner loop is entered with it. The inner body
/// forms `x` again before it uses it, so no use is invalid.
#[test]
fn a_dead_location_may_enter_an_inner_header() {
    assert_accepts(
        format!(
            "fn probe(e: &u64) -> result: u64 writes(e) {{
  let x = &e^;
  for (i in 0_u64..2_u64) {{
    for (j in 0_u64..2_u64) {{
      set x = &e^;
      set x^ = 1_u64;
    }}
    let y = 5_u64;
    set x = &y;
  }}
  return 0_u64;
}}
{MAIN}"
        )
        .as_bytes(),
    );
}

/// `r` enters on `first` or `second`, where `p` and `q` are two ranges of
/// `xs`, and the body writes through it before it takes another field of an
/// element of a range formed there.
fn range_program(second: &str) -> Vec<u8> {
    format!(
        "struct Pair {{
  a: Box<u64>;
  b: Box<u64>;
}}

fn probe(xs: &Array<Pair, 4>, c: u64) -> result: u64 writes(xs) {{
  let n = &xs^.len;
  let p = &xs^[0_u64..2_u64];
  let q = &xs^[1_u64..3_u64];
  let r = if c == 0_u64 {{
    give &p^[0_u64].b;
  }} else {{
    give {second};
  }}
  for (k in 0_u64..2_u64) {{
    set r^ = box_new::<u64>(value: 5_u64);
    let t = &xs^[0_u64..2_u64];
    set r = &t^[k].a;
  }}
  return n^;
}}
{MAIN}"
    )
    .into_bytes()
}

/// [REF-1] both endpoints of a range step, and the index below it, have one
/// identity under two alternatives, so the cover keeps both steps and no
/// write through it reaches the array's measure.
#[test]
fn a_loop_cover_keeps_the_range_step_of_two_entering_paths() {
    assert_accepts(&range_program("&q^[1_u64].b"));
}

/// [REF-1, REF-2] a range step and an index step are of two kinds: the common
/// prefix ends above them, and the cover of `xs` includes its measure.
#[test]
fn a_loop_cover_ends_where_step_kinds_differ() {
    assert_rule_at(&range_program("&xs^[1_u64].b"), SemanticRule::Ref2, "n^");
}

/// [REF-1, REF-2] an identity belongs to one holder: `r` and `s` enter on the
/// same elements and are rebound alike, and yet may name one element, so the
/// write through `r` may replace the box `m` names a part of.
#[test]
fn two_holders_of_the_same_shapes_share_no_identity() {
    let source = format!(
        "struct Pair {{
  a: Box<u64>;
  b: Box<u64>;
}}

fn probe(xs: &Array<Pair, 4>, c: u64) -> result: u64 writes(xs) {{
  let total = 0_u64;
  let r = if c == 0_u64 {{
    give &xs^[0_u64].a;
  }} else {{
    give &xs^[1_u64].b;
  }}
  let s = if c == 1_u64 {{
    give &xs^[0_u64].a;
  }} else {{
    give &xs^[1_u64].b;
  }}
  for (k in 0_u64..2_u64) {{
    let m = &s^.inner;
    set r^ = box_new::<u64>(value: 5_u64);
    set total = m^;
    set r = &xs^[k].a;
    set s = &xs^[k].b;
  }}
  return total;
}}
{MAIN}"
    );
    assert_rule_at(source.as_bytes(), SemanticRule::Ref2, "m^");
}

/// [REF-1] a cover keeps "every readonly restriction crossed at formation":
/// the outer header describes `x` as a cover of `xs` that took in `last`, and
/// the inner header, which `x` enters with that cover, keeps what it crossed.
/// A write there is refused where `last` is the array's readonly measure, and
/// accepted where it is an element.
#[test]
fn a_cover_entering_an_inner_header_keeps_its_readonly_restriction() {
    let program = |last: &str| {
        format!(
            "struct Row {{
  cells: Array<u64, 4>;
  total: u64;
}}

fn probe(row: &Row) -> result: u64 writes(row) {{
  let x = &row^.total;
  for (i in 0_u64..2_u64) {{
    for (j in 0_u64..2_u64) {{
      set x^ = 1_u64;
      set x = &row^.cells[j];
    }}
    set x = &row^.{last};
  }}
  return 0_u64;
}}
{MAIN}"
        )
    };
    assert_accepts(program("cells[3_u64]").as_bytes());
    assert_rule_at(program("cells.len").as_bytes(), SemanticRule::Type2, "x^");
}
