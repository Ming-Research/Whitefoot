//! A throw-away survey of the range clauses the draft admits.
use super::{MAIN, judge};
use crate::RuleSet;
use crate::semantic::draft_decisions::decisions;

fn said(name: &str, items: &str) {
    let source = format!("{items}{MAIN}");
    let (verdict, made) = decisions(|| judge(&source, RuleSet::Draft));
    let text = verdict.err().map_or_else(|| "ACCEPTED".to_owned(), |f| f.to_string().lines().take(14).collect::<Vec<_>>().join(" ~ "));
    let made = made.iter().map(|(n, d)| format!("{n}={d:?}")).collect::<Vec<_>>().join("; ");
    println!("@@ {name} :: {made} :: {}", text.chars().take(700).collect::<String>());
}

const ITEMS: &str = "enum Mode {\n  Idle();\n  Busy(at: u64);\n}\n\n";

#[test]
fn survey_2126() {
    let head = "v: &[u64], w: &[i32], m: &[Mode], n: &[Mode], x: &[f64], low: u64, high: u64, i: i32";
    let pass = "v: v, w: w, m: m, n: n, x: x, low: low, high: high, i: i";
    let forms = [
        ("eq or eq", "", "bor(v^[k] == 0_u64, v^[k] == 1_u64)"),
        ("eq and eq", "", "band(v^[k] == low, v^[k] == high)"),
        ("not and", "", "bnot(band(v^[k] == 0_u64, low < high))"),
        ("not or", "", "bnot(bor(v^[k] == 0_u64, low < high))"),
        ("xor", "", "bxor(v^[k] == 0_u64, low < high)"),
        ("or of bound", "", "bor(k < low, v^[k] == 0_u64)"),
        ("nested", "", "bor(band(v^[k] == 0_u64, low < high), bxor(v^[k] == 1_u64, high < k))"),
        ("guard or", "when bor(k == low, k == high)", "v^[k] == 0_u64"),
        ("guard not and", "when bnot(band(k < low, k < high))", "v^[k] == 0_u64"),
        ("guard xor", "when bxor(v^[k] == 0_u64, k < high)", "v^[k] <= 4_u64"),
        ("add defined", "", "v^[k] +defined high"),
        ("sub defined", "", "v^[k] -defined high"),
        ("mul defined", "", "v^[k] *defined high"),
        ("div defined", "", "w^[k] /defined i"),
        ("rem defined", "", "w^[k] %defined i"),
        ("neg defined", "", "ineg.defined(w^[k])"),
        ("cvt defined", "", "cvt.defined::<u64, u8>(v^[k])"),
        ("float cvt defined", "", "cvt.defined::<f64, u8>(x^[k])"),
        ("not defined", "", "bnot(v^[k] +defined high)"),
        ("defined or", "", "bor(v^[k] == 0_u64, v^[k] +defined high)"),
        ("defined no element", "", "low +defined high"),
        ("defined bound operand", "", "k +defined high"),
        ("guard defined", "when v^[k] +defined high", "v^[k] <= 4_u64"),
        ("guard not defined", "when bnot(v^[k] +defined high)", "low <= 4_u64"),
        ("row of element", "", "imin(v^[k], high) <= 4_u64"),
        ("row of element twice", "", "imin(imin(v^[k], low), high) <= 4_u64"),
        ("cvt wrap of element", "", "cvt.wrap::<u64, u8>(v^[k]) <= 4_u8"),
        ("row of parameters", "", "v^[k] <= imin(low, high)"),
        ("defined of a row", "", "imin(v^[k], low) +defined high"),
        ("float compare", "", "fge(x^[k], 0.0_f64) is True"),
        ("row in guard", "when imin(v^[k], high) <= 4_u64", "v^[k] <= 9_u64"),
        ("row in subscript", "when k < 4_u64", "v^[imin(v^[k], low)] <= 9_u64"),
        ("variant or", "", "bor(m^[k] is Idle, v^[k] == 0_u64)"),
        ("payload under or", "", "bor(m^[k].Busy.at == 0_u64, m^[k].Busy.at == 1_u64)"),
        ("payload defined", "", "m^[k].Busy.at +defined high"),
        ("enum eq", "", "m^[k] == n^[k]"),
        ("enum ne", "", "m^[k] != n^[k]"),
        ("enum eq in or", "", "bor(m^[k] == n^[k], low == high)"),
        ("enum ne in or", "", "bor(m^[k] != n^[k], low == high)"),
        ("guard enum eq", "when m^[k] == n^[k]", "v^[k] == 0_u64"),
        ("guard not enum eq", "when bnot(m^[k] == n^[k])", "v^[k] == 0_u64"),
        ("float eq", "", "x^[k] == x^[k]"),
    ];
    for (name, guard, conclusion) in forms {
        let guard = if guard.is_empty() { String::new() } else { format!(" {guard}") };
        let clause = format!("requires forall each(k in 0_u64..4_u64){guard}: {conclusion};");
        let lens = "  requires v^.len == 4_u64;\n  requires w^.len == 4_u64;\n  requires m^.len == 4_u64;\n  requires n^.len == 4_u64;\n  requires x^.len == 4_u64;\n";
        let need = format!("{ITEMS}fn need({head}) -> r: unit pure contract {{\n{lens}  {clause}\n}} {{\n  return unit;\n}}\n\n");
        let probe = |given: &str| format!("{need}fn probe({head}) -> r: unit pure contract {{\n{lens}{given}}} {{\n  need({pass});\n  return unit;\n}}\n");
        said(&format!("given {name}"), &probe(&format!("  {clause}\n")));
        said(&format!("bare {name}"), &probe(""));
    }
    // Places a range clause is written in.
    let uses = [
        ("ensures or", "fn probe(v: &[u64]) -> r: unit writes(v) contract {\n  requires v^.len == 2_u64;\n  ensures forall done(k in 0_u64..2_u64): bor(v^[k] == 0_u64, v^[k] == 1_u64);\n} {\n  set v^[0_u64] = 0_u64;\n  set v^[1_u64] = 1_u64;\n  return unit;\n}\n"),
        ("ensures or false", "fn probe(v: &[u64]) -> r: unit writes(v) contract {\n  requires v^.len == 2_u64;\n  ensures forall done(k in 0_u64..2_u64): bor(v^[k] == 0_u64, v^[k] == 1_u64);\n} {\n  set v^[0_u64] = 0_u64;\n  set v^[1_u64] = 2_u64;\n  return unit;\n}\n"),
        ("ensures defined", "fn probe(v: &[u64]) -> r: unit writes(v) contract {\n  requires v^.len == 2_u64;\n  ensures forall done(k in 0_u64..2_u64): v^[k] +defined 9_u64;\n} {\n  set v^[0_u64] = 0_u64;\n  set v^[1_u64] = 1_u64;\n  return unit;\n}\n"),
        ("ensures unchanged or", "fn probe(v: &[u64]) -> r: unit writes(v) contract {\n  requires v^.len == 2_u64;\n  ensures forall done(k in 0_u64..2_u64): bor(v^[k] unchanged, v^[k] == 1_u64);\n} {\n  set v^[1_u64] = 1_u64;\n  return unit;\n}\n"),
        ("ensures unchanged guard", "fn probe(v: &[u64]) -> r: unit writes(v) contract {\n  requires v^.len == 2_u64;\n  ensures forall done(k in 0_u64..2_u64) when bnot(v^[k] unchanged): v^[k] == 1_u64;\n} {\n  set v^[1_u64] = 1_u64;\n  return unit;\n}\n"),
        ("loop or", "fn probe(v: &[u64]) -> r: unit writes(v) contract {\n  ensures forall done(k in 0_u64..v^.len): bor(v^[k] == 0_u64, v^[k] == 1_u64);\n} {\n  let count = v^.len;\n  for (\n    k in 0_u64..count,\n    invariant forall done(q in 0_u64..k): bor(v^[q] == 0_u64, v^[q] == 1_u64)\n  ) {\n    set v^[k] = 1_u64;\n  }\n  return unit;\n}\n"),
        ("loop defined", "fn probe(v: &[u64], high: u64) -> r: unit writes(v) contract {\n  requires high <= 9_u64;\n  ensures forall done(k in 0_u64..v^.len): v^[k] +defined high;\n} {\n  let count = v^.len;\n  for (\n    k in 0_u64..count,\n    invariant forall done(q in 0_u64..k): v^[q] +defined high\n  ) {\n    set v^[k] = 1_u64;\n  }\n  return unit;\n}\n"),
        ("use or", "fn probe(v: &[u64]) -> r: u64 reads(v) contract {\n  requires v^.len == 2_u64;\n  requires forall low(k in 0_u64..2_u64): bor(v^[k] == 0_u64, v^[k] == 1_u64);\n  ensures r <= 1_u64;\n} {\n  return v^[1_u64];\n}\n"),
        ("use defined", "fn probe(v: &[u64], high: u64) -> r: u64 reads(v) contract {\n  requires v^.len == 2_u64;\n  requires forall low(k in 0_u64..2_u64): v^[k] +defined high;\n} {\n  let one = v^[1_u64];\n  return one + high;\n}\n"),
        ("use defined past", "fn probe(v: &[u64], high: u64) -> r: u64 reads(v) contract {\n  requires v^.len == 2_u64;\n  requires forall low(k in 0_u64..1_u64): v^[k] +defined high;\n} {\n  let one = v^[1_u64];\n  return one + high;\n}\n"),
        ("type or", "struct Bits {\n  public readonly row: Array<u64, 4>;\n  invariant forall bits(b): (k in 0_u64..4_u64): bor(b.row[k] == 0_u64, b.row[k] == 1_u64);\n}\n\nfn probe(b: Bits) -> r: u64 pure contract {\n  ensures r <= 1_u64;\n} {\n  return b.row[2_u64];\n}\n"),
        ("type or b", "struct Bits {\n  public readonly row: Array<u64, 4>;\n  invariant (b): forall bits(k in 0_u64..4_u64): bor(b.row[k] == 0_u64, b.row[k] == 1_u64);\n}\n\nfn probe(b: Bits) -> r: u64 pure contract {\n  ensures r <= 1_u64;\n} {\n  return b.row[2_u64];\n}\n"),
        ("type defined", "struct Bits {\n  public readonly row: Array<u64, 4>;\n  invariant (b): forall bits(k in 0_u64..4_u64): b.row[k] +defined 9_u64;\n}\n\nfn probe(b: Bits) -> r: u64 pure {\n  let one = b.row[2_u64];\n  return one + 9_u64;\n}\n"),
        ("step or", "fn probe(v: &[u64], low: u64) -> r: u64 pure contract {\n  requires v^.len == 2_u64;\n  requires low < 2_u64;\n  requires forall bits(k in 0_u64..2_u64): bor(v^[k] == 0_u64, v^[k] == 1_u64);\n} {\n  invariant small: v^[low] <= 1_u64 {\n    use bits(low);\n  }\n  return 0_u64;\n}\n"),
        ("step and", "fn probe(v: &[u64], low: u64) -> r: u64 pure contract {\n  requires v^.len == 2_u64;\n  requires low < 2_u64;\n  requires forall bits(k in 0_u64..2_u64): band(v^[k] <= 1_u64, v^[k] <= low);\n} {\n  invariant small: v^[low] <= 1_u64 {\n    use bits(low);\n  }\n  return 0_u64;\n}\n"),
        ("routed or", "fn probe(v: &[u64]) -> r: Option<u64> pure contract {\n  requires v^.len == 2_u64;\n  requires forall bits(k in 0_u64..2_u64): bor(v^[k] == 0_u64, v^[k] == 1_u64);\n  ensures when Some(value: at): forall one(k in at..at + 1_u64): bor(v^[k] == 0_u64, v^[k] == 1_u64);\n} {\n  return Some<u64>(value: 1_u64);\n}\n"),
        ("two bound or", "fn probe(v: &[u64]) -> r: unit pure contract {\n  requires v^.len == 4_u64;\n  requires forall pairs(a in 0_u64..4_u64, b in 0_u64..4_u64): bor(a == b, v^[a] != v^[b]);\n  requires v^[1_u64] == v^[2_u64];\n} {\n  invariant never: 1_u64 <= 0_u64;\n  return unit;\n}\n"),
        ("plain defined", "fn need(a: u64, b: u64) -> r: unit pure contract {\n  requires a *defined b;\n} {\n  return unit;\n}\n\nfn probe(a: u64, b: u64) -> r: unit pure contract {\n  requires a <= 9_u64;\n  requires b <= 9_u64;\n} {\n  need(a: a, b: b);\n  return unit;\n}\n"),
        ("owed product by intervals", "fn need(v: &[u64], b: u64) -> r: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] *defined b;\n} {\n  return unit;\n}\n\nfn probe(v: &[u64], b: u64) -> r: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] <= 9_u64;\n  requires b <= 9_u64;\n} {\n  need(v: v, b: b);\n  return unit;\n}\n"),
        ("owed sum by bound", "fn need(v: &[u64], b: u64) -> r: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] +defined b;\n} {\n  return unit;\n}\n\nfn probe(v: &[u64], b: u64) -> r: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] <= 9_u64;\n  requires b <= 9_u64;\n} {\n  need(v: v, b: b);\n  return unit;\n}\n"),
    ];
    for (name, items) in uses {
        said(name, items);
    }
    for (name, high) in [("case pos", "3"), ("case neg", "4")] {
        said(name, &format!("fn needs(row: &[u64], low: u64, high: u64) -> result: unit pure contract {{\n  requires forall inside(k in 0_u64..row^.len) when band(low <= k, k < high): bor(row^[k] == 0_u64, row^[k] == 1_u64), row^[k] +defined high;\n}} {{\n  return unit;\n}}\n\nfn probe() -> r: unit pure {{\n  let items = array_filled::<u64, 4>(value: 0_u64);\n  set items[3_u64] = 7_u64;\n  needs(row: &items[0_u64..4_u64], low: 1_u64, high: {high}_u64);\n  return unit;\n}}\n"));
    }
}
