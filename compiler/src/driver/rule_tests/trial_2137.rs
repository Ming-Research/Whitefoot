//! Temporary: the questions of #2137 put to the checker, each timed.

use super::{MAIN, judge};
use crate::semantic::decisions::decisions;
use std::time::Instant;

const ITEMS: &str = "struct Pair {
  lo: u64;
  hi: u64;
  secret: u64;
  invariant ordered(pair): pair.lo <= pair.hi;
}

struct Plain {
  lo: u64;
  hi: u64;
  secret: u64;
}

fn bump_plain(p: &Plain) -> result: unit writes(p.lo) {
  set p^.lo = 0_u64;
  return unit;
}

fn bump(p: &Pair) -> result: unit writes(p.lo) {
  set p^.lo = 0_u64;
  return unit;
}

";

fn need(name: &str, holder: &str, field: &str, bound: u64) -> String {
    format!(
        "fn {name}(v: &{holder}) -> result: unit pure contract {{
  requires forall small(k in 0_u64..v^.len): v^[k].{field} <= {bound}_u64;
}} {{
  return unit;
}}

"
    )
}

fn known(name: &str, base: &str, field: &str, bound: u64) -> String {
    format!("  requires forall {name}(k in 0_u64..{base}^.len): {base}^[k].{field} <= {bound}_u64;\n")
}

/// The calls: `ws` is a run of `Pair`.
fn calls(field: &str, bound: u64, body: &str) -> String {
    calls_of("Pair", field, bound, body)
}

fn calls_of(holder: &str, field: &str, bound: u64, body: &str) -> String {
    let need = need("need", &format!("[{holder}]"), field, bound);
    let lows = known("lows", "ws", "lo", 5);
    let highs = known("highs", "ws", "hi", 5);
    format!(
        "{ITEMS}{need}fn probe(ws: &[{holder}], i: u64, m: u64, a: u64, b: u64) -> result: unit writes(ws) contract {{
  requires i < ws^.len;
  requires m < ws^.len;
{lows}{highs}}} {{
{body}  need(v: ws);
  return unit;
}}
{MAIN}"
    )
}

/// The chosen arrays: `ws` and `us` are windows of `Plain`.
fn chosen(second: u64, asked: u64, write: &str, twice: bool, guarded: bool) -> String {
    let need = need("need", "Slots<Plain, 8>", "hi", asked);
    let one = known("ones", "ws", "hi", 5);
    let two = known("twos", "us", "hi", second);
    let step = |flag: &str| {
        if guarded {
            format!("  if {flag} < 10_u64 {{\n    set {write} = 9_u64;\n  }}\n")
        } else {
            format!("  set {write} = 9_u64;\n")
        }
    };
    let row = if write.starts_with("ws") { "writes(ws)" } else { "writes(ws), writes(us)" };
    let steps = if twice { step("a") + &step("b") } else { step("a") };
    format!(
        "{ITEMS}{need}fn probe(ws: &Slots<Plain, 8>, us: &Slots<Plain, 8>, i: u64, m: u64, a: u64, b: u64) -> result: unit {row} contract {{
  requires i < ws^.len;
  requires i < us^.len;
{one}{two}}} {{
  let r = if m < 10_u64 {{
    give &ws^;
  }} else {{
    give &us^;
  }}
{steps}  need(v: r);
  return unit;
}}
{MAIN}"
    )
}

fn remainder(divisor: u64) -> String {
    format!(
        "fn bounded(x: u64, y: u64) -> result: unit pure contract {{
  requires x <= y;
}} {{
  return unit;
}}

fn probe(a: u64) -> result: unit pure contract {{
  requires a < 1000_u64;
}} {{
  for (i in 0_u64..8_u64) {{
    let r = a % 3_u64;
    let q = a / {divisor}_u64;
    let v = q * 3_u64;
    let sum = v + r;
    bounded(x: sum, y: a);
  }}
  return unit;
}}
{MAIN}"
    )
}

#[test]
fn the_questions_of_2137() {
    let twice = "  if a < 10_u64 {\n    bump(p: &ws^[i]);\n  }\n  if b < 10_u64 {\n    bump(p: &ws^[i]);\n  }\n";
    let set_hi = "  if a < 10_u64 {\n    set ws^[i].hi = 9_u64;\n  }\n";
    let bound = "  let r = &ws^[i];\n  let count = ws^.len;\n  for (q in 0_u64..count) {\n    set r = &ws^[q];\n  }\n";
    let loops = |calls: usize| bound.to_owned() + &"  bump_plain(p: r);\n".repeat(calls);
    let third = loops(2) + "  let s = &ws^[m];\n  bump_plain(p: s);\n";
    let programs = [
        ("calls lo 5", calls("lo", 5, twice)),
        ("one call lo 5", calls("lo", 5, "  bump(p: &ws^[i]);\n")),
        ("two calls in a row lo 5", calls("lo", 5, "  bump(p: &ws^[i]);\n  bump(p: &ws^[i]);\n")),
        ("one conditional call lo 5", calls("lo", 5, "  if a < 10_u64 {\n    bump(p: &ws^[i]);\n  }\n")),
        ("two conditional calls, no invariant, hi 5", calls_of("Plain", "hi", 5, &twice.replace("bump(", "bump_plain("))),
        ("calls lo 4", calls("lo", 4, twice)),
        ("calls hi 5", calls("hi", 5, twice)),
        ("calls hi 4", calls("hi", 4, twice)),
        ("hi written, hi 5", calls("hi", 5, set_hi)),
        ("loop one", calls_of("Plain", "hi", 5, &loops(1))),
        ("loop two", calls_of("Plain", "hi", 5, &loops(2))),
        ("loop two hi 4", calls_of("Plain", "hi", 4, &loops(2))),
        ("loop three", calls_of("Plain", "hi", 5, &third)),
        ("143", chosen(5, 5, "ws^[i].lo", true, true)),
        ("145", chosen(6, 6, "ws^[i].lo", true, true)),
        ("145 with 5", chosen(6, 5, "ws^[i].lo", true, true)),
        ("198", chosen(5, 5, "ws^[i].secret", true, true)),
        ("200", chosen(5, 5, "r^[i].lo", false, true)),
        ("201", chosen(5, 5, "r^[i].lo", true, true)),
        ("204", chosen(5, 4, "r^[i].lo", true, true)),
        ("206", chosen(5, 5, "r^[i].lo", false, false)),
        ("207", chosen(5, 5, "r^[i].lo", true, false)),
        ("hi written through r", chosen(5, 5, "r^[i].hi", false, false)),
        ("remainder 3", remainder(3)),
        ("remainder 2", remainder(2)),
    ];
    for (name, source) in programs {
        for round in 0..2 {
            let start = Instant::now();
            let (verdict, made) = decisions(|| judge(&source));
            let took = start.elapsed().as_micros();
            let rule = verdict.as_ref().err().and_then(|failure| failure.rule_id().map(str::to_owned));
            let made = made.iter().filter(|(function, _)| function == "probe").collect::<Vec<_>>();
            println!("CHECK {name}, {round}: {took} us, {made:?}, {rule:?}");
            if round == 0 && let Err(failure) = verdict {
                for line in failure.to_string().lines().filter(|line| ["place:", "atom:", "expected_row"].iter().any(|key| line.trim_start().starts_with(key))) {
                    println!("{line}");
                }
            }
        }
    }
}
