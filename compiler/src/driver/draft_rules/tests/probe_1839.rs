//! Temporary probe of #1839: prints what both rule sets answer today.

use super::super::super::{FrontEnd, with_checked_program_using};
use super::{MAIN, judge};
use crate::semantic::draft_decisions::decisions;
use crate::semantic::kernel::permission::recording::Recording;
use crate::semantic::kernel::permission::report::lines;
use crate::semantic::kernel::relation::recording::Recording as Relations;
use crate::{CompilerLimits, RuleSet, SourceInput};

fn permissions(source: &str) -> String {
    let _contracts = Relations::contracts_only();
    let recording = Recording::start();
    let checked = with_checked_program_using(
        &[SourceInput::new("draft.wf", source.as_bytes())],
        None,
        CompilerLimits::default(),
        FrontEnd::under(RuleSet::Draft),
        crate::VerdictScope::BUNDLE,
        |checked, _| Ok(checked.data.permission.clone()),
    );
    let groups = recording.finish();
    let mut out = String::new();
    let active = checked.ok();
    let rejected = active.is_none();
    for record in groups.into_iter().filter(|group| rejected || group.old.is_some()).flat_map(|group| group.functions) {
        if !record.function.starts_with("probe") {
            continue;
        }
        match &record.permissions {
            Ok(permissions) => {
                for line in lines(permissions, |node| record.spell(node).lines().next().unwrap_or_default().to_owned()) {
                    out.push_str(&format!("    new {}: {line}\n", record.function));
                }
            }
            Err(failure) => out.push_str(&format!("    new {}: failure {}\n", record.function, failure.0)),
        }
        if let Some(function) = active.as_ref().and_then(|active| active.named(&record.function)) {
            for pair in &function.pairs {
                out.push_str(&format!(
                    "    old {}: {} | {}: {}\n",
                    record.function,
                    pair.first.callee_name,
                    pair.second.callee_name,
                    pair.verdict.is_eligible()
                ));
            }
        }
    }
    out
}

fn look(name: &str, items: &str, overlap: bool) -> String {
    let source = if items.contains("fn main()") { items.to_owned() } else { format!("{items}{MAIN}") };
    let mut out = format!("=== {name}\n");
    for rules in [RuleSet::Active, RuleSet::Draft] {
        let (verdict, made) = decisions(|| judge(&source, rules));
        let text = verdict.err().map_or_else(|| "accepted".to_owned(), |failure| failure.to_string());
        let short = text.lines().take(14).map(|line| line.chars().take(400).collect::<String>()).collect::<Vec<_>>().join("\n      ");
        out.push_str(&format!("  {rules:?}: {short}\n"));
        for (function, decision) in made.iter().filter(|(function, _)| function.starts_with("probe")) {
            out.push_str(&format!("    {function}: {}\n", format!("{decision:?}").chars().take(200).collect::<String>()));
        }
    }
    if overlap {
        out.push_str(&permissions(&source));
    }
    out
}

const PAIR: &str = "struct Pair {
  low: u64;
  high: u64;
}

";

#[test]
fn probe_a_joins() {
    let mut out = String::new();
    for (kind, joined) in [("joined", "  if first {\n    set s = Pair(low: b, high: a);\n  }\n"), ("plain", "")] {
        let head = |requires: &str, body: &str| {
            format!("{PAIR}fn probe(x: u64, y: u64, a: u64, b: u64, first: Bool, second: Bool) -> result: unit pure{requires} {{\n  let s = Pair(low: a, high: b);\n{joined}{body}  return unit;\n}}\n")
        };
        let small = " contract {\n  requires a <= 10_u64;\n  requires b <= 10_u64;\n  requires x <= 100_u64;\n}";
        out += &look(&format!("1 arm form, {kind}"), &head("", "  let low = 0_u64;\n  if second {\n    if s.low < y {\n      return unit;\n    }\n    set low = 1_u64;\n  } else {\n    set low = 2_u64;\n    if s.low < y {\n      return unit;\n    }\n  }\n  invariant kept: y <= s.low;\n"), false);
        out += &look(&format!("1 transition, {kind}"), &head(small, "  let before = x;\n  if second {\n    set x = x + s.low;\n  }\n  invariant most: x <= before + s.low;\n"), false);
        out += &look(&format!("1 taken from above, {kind}"), &head("", "  let before = x;\n  if second {\n    set x = x -wrap s.low;\n    set x = before;\n  }\n  let z = y;\n  if first {\n    set z = s.low;\n  }\n  invariant one: z <= y + s.low;\n"), false);
        out += &look(&format!("1 exact in both arms, {kind}"), &head(small, "  let before = x;\n  if second {\n    set x = x + s.low;\n  } else {\n    let other = x + s.low;\n    set x = other;\n  }\n  invariant most: x == before + s.low;\n"), false);
        out += &look(&format!("1 control beyond, {kind}"), &head(small, "  let before = x;\n  if second {\n    set x = x + s.low;\n  }\n  invariant most: x + 1_u64 <= before + s.low;\n"), false);
    }
    for (kind, joined, last) in [("joined", true, 9), ("plain", false, 9), ("joined, beyond", true, 8)] {
        let again = if joined { "  if first {\n    set s = Pair(low: b, high: a);\n  }\n" } else { "" };
        out += &look(&format!("1 a range fact's premise, {kind}"), &format!("{PAIR}fn probe(v: &[u64], x: u64, a: u64, b: u64, first: Bool) -> result: unit reads(v) contract {{\n  requires x <= 100_u64;\n  requires forall small(k in 0_u64..v^.len): v^[k] <= 9_u64;\n}} {{\n  let s = Pair(low: a, high: b);\n{again}  let before = x;\n  if s.low < 50_u64 {{\n    set x = x + s.low;\n  }}\n  if s.low < 60_u64 {{\n    let top = before + s.low;\n    if top < v^.len {{\n      let seen = v^[x];\n      invariant least: seen <= {last}_u64;\n    }}\n  }}\n  return unit;\n}}\n"), false);
    }
    let need = "fn wipe(part: &[u64]) -> result: unit writes(part) {\n  for (i in 0_u64..part^.len) {\n    set part^[i] = 9_u64;\n  }\n  return unit;\n}\n\nfn need(v: &[u64]) -> result: unit pure contract {\n  requires forall small(k in 0_u64..v^.len): v^[k] < 4_u64;\n} {\n  return unit;\n}\n\n";
    for (kind, body) in [
        ("straight", "  let last = v^[3_u64];\n"),
        ("through an overlapping slice", "  let tail = &v^[2_u64..4_u64];\n  let last = tail^[1_u64];\n"),
        ("the written one, through the slice", "  let tail = &v^[2_u64..4_u64];\n  let last = tail^[0_u64];\n"),
    ] {
        out += &look(&format!("3 {kind}"), &format!("{need}fn probe(v: &[u64]) -> result: unit writes(v) contract {{\n  requires v^.len == 4_u64;\n  requires forall low(k in 3_u64..4_u64): v^[k] < 4_u64;\n}} {{\n  wipe(part: &v^[1_u64..3_u64]);\n{body}  invariant small: last < 4_u64;\n  return unit;\n}}\n"), false);
    }
    for (kind, body) in [
        ("no invariant", ""),
        ("one line", "  invariant two: part^.len == 2_u64;\n"),
        ("measure of a parameter", "  let n = v^.len;\n"),
    ] {
        let row = if body.contains("let n") { "reads(v.len)" } else { "pure" };
        out += &look(&format!("4 {kind}"), &format!("{need}fn probe(v: &[u64], given: Bool) -> result: unit {row} contract {{\n  requires v^.len == 4_u64;\n  requires forall low(k in 0_u64..4_u64): v^[k] < 4_u64;\n}} {{\n  let part = &v^[0_u64..2_u64];\n  if given {{\n    set part = &v^[2_u64..4_u64];\n  }}\n{body}  need(v: part);\n  return unit;\n}}\n"), false);
    }
    out += &look("4 subscript of a joined slice", "fn probe(v: &[u64], given: Bool) -> result: u64 reads(v) contract {\n  requires v^.len == 4_u64;\n} {\n  let part = &v^[0_u64..2_u64];\n  if given {\n    set part = &v^[2_u64..4_u64];\n  }\n  return part^[1_u64];\n}\n", false);
    let body = "  let count = rows^[i].len;\n  if 1_u64 <= count {\n    let gone = take_back(window: &rows^[i]);\n  }\n  let now = rows^[r].len;\n";
    for (kind, stated, last) in [("unstated", "", "9"), ("stated", "  invariant bound: now <= 8_u64;\n", "9"), ("beyond", "", "8")] {
        out += &look(&format!("11 {kind} {last}"), &format!("fn probe(rows: &Array<Slots<u64, 8>, 4>, values: &[u64], i: u64, r: u64) -> result: unit reads(values), writes(rows) contract {{\n  requires i < 4_u64;\n  requires r == i;\n  requires values^.len == 9_u64;\n  requires forall small(k in 0_u64..values^.len): values^[k] <= 9_u64;\n}} {{\n{body}{stated}  let found = values^[now];\n  invariant last: found <= {last}_u64;\n  return unit;\n}}\n"), false);
    }
    let shelf = "struct Leaf {\n  left: u64;\n  right: u64;\n}\n\nstruct Box1 {\n  pair: Leaf;\n}\n\nstruct Shelf {\n  pair: Leaf;\n  box1: Box1;\n}\n\n";
    for (kind, again, read) in [("cover right", "&s.box1.pair", "right"), ("same right", "&s.pair", "right"), ("cover left", "&s.box1.pair", "left")] {
        out += &look(&format!("13 {kind}"), &format!("{shelf}fn probe(n: u64) -> result: u64 pure {{\n  let c = Leaf(left: 1_u64, right: 2_u64);\n  let d = Leaf(left: 5_u64, right: 6_u64);\n  let b = Box1(pair: d);\n  let s = Shelf(pair: c, box1: b);\n  let x = &s.pair;\n  for (i in 0_u64..n) {{\n    set x^.left = 0_u64;\n    set x = {again};\n  }}\n  return 10_u64 / s.pair.{read};\n}}\n"), false);
    }
    for (kind, returned) in [("pair", "  let kept = s.pair;\n  return 10_u64 / kept.right;"), ("nested right", "  return 10_u64 / s.box1.pair.right;"), ("nested left", "  return 10_u64 / s.box1.pair.left;")] {
        out += &look(&format!("13 {kind}"), &format!("{shelf}fn probe(n: u64) -> result: u64 pure {{\n  let c = Leaf(left: 1_u64, right: 2_u64);\n  let d = Leaf(left: 5_u64, right: 6_u64);\n  let b = Box1(pair: d);\n  let s = Shelf(pair: c, box1: b);\n  let x = &s.pair;\n  for (i in 0_u64..n) {{\n    set x^.left = 0_u64;\n    set x = &s.box1.pair;\n  }}\n{returned}\n}}\n"), false);
    }
    for (kind, inside) in [
        ("other payload written", "    match &m {\n      One(foo: c) => {\n      }\n      Two(left: d) => {\n        set d^ = 0_u64;\n      }\n    }\n"),
        ("nothing written", "    match &m {\n      One(foo: c) => {\n      }\n      Two(left: d) => {\n        let z = d^;\n      }\n    }\n"),
        ("same payload written", "    match &m {\n      One(foo: c) => {\n        set c^ = 0_u64;\n      }\n      Two(left: d) => {\n      }\n    }\n"),
        ("replaced whole", "    set m = given;\n"),
    ] {
        out += &look(&format!("14 {kind}"), &format!("enum Side {{\n  One(foo: u64);\n  Two(left: u64);\n}}\n\nfn probe(n: u64, given: Side) -> result: u64 pure {{\n  let m = given;\n  match &m {{\n    One(foo: a) => {{\n      if a^ == 0_u64 {{\n        return 0_u64;\n      }}\n    }}\n    Two(left: b) => {{\n      return 0_u64;\n    }}\n  }}\n  for (i in 0_u64..n) {{\n{inside}  }}\n  match &m {{\n    One(foo: k) => {{\n      return 10_u64 / k^;\n    }}\n    Two(left: l) => {{\n      return 0_u64;\n    }}\n  }}\n}}\n"), false);
    }
    panic!("{out}");
}

const SETS: &str = "const letters: Array<u8, 2> =[97_u8, 98_u8];

struct Node {
  users: ConcurrentHashMap<u64>;
  size: u64;
  next: Option<Box<Node>>;
}

fn total(entries: &Entries<u64>) -> result: u64 reads(entries) {
  return entries^.len;
}

fn count_of(keys: &KeySet) -> result: u64 reads(keys) {
  return keys^.len;
}

fn weigh(size: &u64) -> result: u64 reads(size) {
  return size^;
}

fn fill(keys: &KeySet) -> result: unit writes(keys) {
  key_set_insert(keys: keys, key: &letters[0_u64..1_u64]);
  return unit;
}

";

const WORK: &str = "fn settled(value: u64) -> result: u64 pure contract {
  ensures result == value;
  ensures result < 4_u64;
} {
  if value < 4_u64 {
    return value;
  }
  loop @spin {
    let idle = 0_u64;
  }
}

fn stamp(part: &[u64], value: u64) -> result: unit writes(part) {
  let n = part^.len;
  for (i in 0_u64..n) {
    set part^[i] = value;
  }
  return unit;
}

fn sort_n(n: u64) -> result: Result<u64, u64> pure {
  return Ok<u64, u64>(value: n);
}

";

#[test]
fn probe_b_permissions() {
    let mut out = String::new();
    let sets = "keys: &KeySet, other: &KeySet, flag: Bool, n: u64";
    for (kind, row, body) in [
        ("rebound", "reads(keys), writes(other)", "  let chosen = keys;\n  let before = count_of(keys: chosen);\n  set chosen = other;\n  let count = count_of(keys: keys);\n  fill(keys: chosen);\n"),
        ("direct", "reads(keys), writes(other)", "  let count = count_of(keys: keys);\n  fill(keys: other);\n"),
        ("rebound in a branch", "writes(keys), writes(other)", "  let chosen = keys;\n  if flag {\n    set chosen = other;\n  }\n  let count = count_of(keys: keys);\n  fill(keys: chosen);\n"),
        ("rebound in a loop", "writes(keys), writes(other)", "  let chosen = keys;\n  for (i in 0_u64..n) {\n    let count = count_of(keys: keys);\n    fill(keys: chosen);\n    set chosen = other;\n  }\n"),
        ("rebound after", "reads(other), writes(keys)", "  let chosen = keys;\n  let count = count_of(keys: other);\n  fill(keys: chosen);\n  set chosen = other;\n"),
    ] {
        out += &look(&format!("5 {kind}"), &format!("{SETS}fn probe({sets}) -> result: unit {row} {{\n{body}  return unit;\n}}\n"), true);
    }
    for (kind, row, set, read) in [("entries, another set", "reads(root), reads(keys), writes(other)", "other", "total(entries: entries)"), ("entries, the set", "reads(root), reads(other), writes(keys)", "keys", "total(entries: entries)"), ("no entries, another set", "reads(root), reads(keys), writes(other)", "other", "weigh(size: &cursor^.size)")] {
        out += &look(&format!("10 {kind}"), &format!("{SETS}fn probe(root: &Node, keys: &KeySet, other: &KeySet) -> result: u64 {row} {{\n  let size = count_of(keys: other);\n  let cursor = root;\n  let entries = &cursor^.users[keys^];\n  let sum = 0_u64;\n  for (i in 0_u64..2_u64) {{\n    match cursor^.next {{\n      Some(value: child) => {{\n        set cursor = &child^.inner;\n      }}\n      None() => {{\n        break;\n      }}\n    }}\n    set entries = &cursor^.users[keys^];\n  }}\n  let count = {read};\n  fill(keys: {set});\n  return count;\n}}\n"), true);
    }
    for (kind, helper, ty, body) in [
        ("slice", "fn wipe(cells: &[u64], at: u64) -> result: unit writes(cells) contract {\n  requires at < cells^.len;\n} {\n  set cells^[at] = 0_u64;\n  return unit;\n}\n\n", "[u64]", "    if 0_u64 < cells^.len {\n      wipe(cells: cells, at: 0_u64);\n    }\n"),
        ("slice, own element", "fn wipe(cells: &[u64], at: u64) -> result: unit writes(cells[at]) contract {\n  requires at < cells^.len;\n} {\n  set cells^[at] = 0_u64;\n  return unit;\n}\n\n", "[u64]", "    if i < cells^.len {\n      wipe(cells: cells, at: i);\n    }\n"),
        ("window that shrinks", "fn wipe(cells: &Slots<u64, 8>) -> result: unit writes(cells) contract {\n  requires 0_u64 < cells^.len;\n} {\n  let gone = take_back(window: cells);\n  return unit;\n}\n\n", "Slots<u64, 8>", "    if 0_u64 < cells^.len {\n      wipe(cells: cells);\n    }\n"),
        ("pair on a slice", "fn wipe(cells: &[u64], at: u64) -> result: unit writes(cells) contract {\n  requires at < cells^.len;\n} {\n  set cells^[at] = 0_u64;\n  return unit;\n}\n\nfn grown(n: u64) -> result: u64 pure {\n  return n;\n}\n\n", "[u64]", "    if 0_u64 < cells^.len {\n      wipe(cells: cells, at: 0_u64);\n      let seen = cells^.len;\n    }\n"),
    ] {
        out += &look(&format!("7 {kind}"), &format!("{helper}fn probe(cells: &{ty}, n: u64) -> result: unit writes(cells) {{\n  for (i in 0_u64..n) {{\n{body}  }}\n  return unit;\n}}\n"), true);
    }
    for (kind, requires, before) in [
        ("no call fact needed", "  requires a <= end;\n", "settled(value: b)"),
        ("a detour through the call", "  requires a <= end;\n  requires 4_u64 <= b;\n", "settled(value: a)"),
        ("only by the call", "  requires 4_u64 <= end;\n", "settled(value: a)"),
    ] {
        out += &look(&format!("9 {kind}"), &format!("{WORK}fn probe(a: u64, b: u64, end: u64, part: &[u64]) -> result: u64 writes(part) contract {{\n{requires}  requires end <= part^.len;\n  requires b <= end;\n}} {{\n  let first = {before};\n  match sort_n(n: b) {{\n    Ok(value: good) => {{\n      stamp(part: &part^[0_u64..a], value: 1_u64);\n    }}\n    Err(error: bad) => {{\n      let none = bad;\n    }}\n  }}\n  return first;\n}}\n"), true);
    }
    panic!("{out}");
}

#[test]
fn probe_c_forms() {
    let mut out = String::new();
    let frozen = |ty: &str| format!("fn probe(value: {ty}) -> result: Frozen<{ty}> pure {{\n  return frozen_new::<{ty}>(value: move value);\n}}\n");
    for ty in ["ConcurrentHashMap<Shared<u64>>", "ConcurrentHashMap<u64>", "ConcurrentHashMap<Box<Slots<u8>>>", "ConcurrentHashMap<Frozen<u64>>"] {
        out += &look(&format!("6 frozen {ty}"), &frozen(ty), false);
    }
    out += &look("6 frozen struct with a map of handles", &format!("struct Kept {{\n  m: ConcurrentHashMap<Shared<u64>>;\n  n: u64;\n}}\n\n{}", frozen("Kept")), false);
    out += &look("6 frozen literal values", "fn probe() -> result: Frozen<ConcurrentHashMap<Shared<u64>>> pure {\n  let m = map_new::<Shared<u64>>(capacity: 1_u64);\n  return frozen_new::<ConcurrentHashMap<Shared<u64>>>(value: move m);\n}\n", false);
    for (kind, field) in [("map", "ConcurrentHashMap<Shared<Hub>>"), ("option", "Option<Shared<Hub>>"), ("plain map", "ConcurrentHashMap<Shared<u64>>")] {
        out += &look(&format!("6 own handle in a {kind}"), &format!("struct Hub {{\n  links: {field};\n  n: u64;\n}}\n\nfn probe(value: Hub) -> result: Shared<Hub> pure {{\n  return shared_new::<Hub>(value: move value);\n}}\n"), false);
    }
    for (kind, other) in [("map", "ConcurrentHashMap<Shared<Left>>"), ("option", "Option<Shared<Left>>"), ("plain map", "ConcurrentHashMap<u64>")] {
        out += &look(&format!("6 linear state, own handle in a {kind}"), &format!("nodrop struct Left {{\n  right: Option<Shared<Right>>;\n}}\n\nstruct Right {{\n  left: {other};\n}}\n"), false);
        out += &look(&format!("6 linear state itself, own handle in a {kind}"), &format!("nodrop struct Left {{\n  own: {other};\n}}\n\nfn probe(value: Left) -> result: Shared<Left> pure {{\n  return shared_new::<Left>(value: move value);\n}}\n"), false);
    }
    for (kind, define, clause) in [
        ("+wrap", "i +wrap i", "d <= 9_u64"), ("-wrap", "i -wrap j", "d <= 9_u64"), ("*wrap", "i *wrap j", "d <= 9_u64"),
        ("+sat", "i +sat j", "d <= 9_u64"), ("-sat", "i -sat j", "d <= 9_u64"), ("*sat", "i *sat j", "d <= 9_u64"),
        ("+checked", "i +checked j", "i <= 9_u64"), ("/checked", "i /checked j", "i <= 9_u64"), ("%checked", "i %checked j", "i <= 9_u64"),
        ("/", "i / 2_u64", "d <= 9_u64"), ("%", "i % 2_u64", "d <= 9_u64"),
        ("+", "i + j", "d <= 9_u64"), ("* const", "2_u64 * i", "d <= 9_u64"), ("* two values", "i * j", "d <= 9_u64"),
        ("two values by definitions", "i + 1_u64", "d * j <= 9_u64"),
        ("+defined", "i +defined j", "d"), ("imin", "imin(i, j)", "d <= 9_u64"), ("ishr.wrap", "ishr.wrap(i, 2_u32)", "d <= 9_u64"),
        ("cvt.wrap", "cvt.wrap::<u64, u8>(i)", "d <= 9_u8"), ("cvt exact", "cvt::<u64, u8>(i)", "d <= 9_u8"), ("cvt.checked", "cvt.checked::<u64, u8>(i)", "i <= 9_u64"),
        ("cvt widening", "cvt::<u8, u64>(small)", "d <= 9_u64"),
        ("compare", "i < j", "d"), ("truth value", "flag", "d"), ("truth value, written", "i", "flag"), ("float sum", "fadd(f, f)", "fle(d, f)"),
        ("float +", "f + f", "fle(d, f)"),
        ("band", "band(flag, flag)", "d"), ("bnot of a comparison", "i < j", "bnot(d)"), ("value equality", "flag == flag", "d"),
        ("a user call", "same(n: i)", "d <= 9_u64"), ("a constructor", "Some<u64>(value: i)", "i <= 9_u64"), ("popcount", "ipopcount(i)", "d <= 9_u32"),
    ] {
        out += &look(&format!("8 {kind}"), &format!("fn same(n: u64) -> result: u64 pure {{\n  return n;\n}}\n\nfn probe(i: u64, j: u64, small: u8, flag: Bool, f: f64) -> result: unit pure contract {{\n  define d = {define};\n  requires {clause};\n}} {{\n  return unit;\n}}\n"), false);
    }
    panic!("{out}");
}

#[test]
fn probe_d_rows() {
    let mut out = String::new();
    let apart = include_str!("../../../../../research/investigations/downstream-gaps/probes/07-rows-apart.wf");
    let plain = include_str!("../../../../../research/investigations/downstream-gaps/probes/07-rows.wf");
    let valued = |source: &str| source.replace("fn fill(out: &[u64])", "fn fill(out: &[u64], value: u64)").replace("= 1_u64;", "= value;").replace("&bits^[start..end])", "&bits^[start..end], value: i)");
    out += &look("2 rows, plain, a value of each round", &valued(plain), true);
    out += &look("2 rows, apart", apart, true);
    out += &look("2 rows, apart, a value of each round", &valued(apart), true);
    out += &look("2 rows, apart, another multiplicity", &valued(apart).replace("use words times (a", "use count times (a"), true);
    out += &look("2 rows, apart, a false step", &valued(apart).replace("a + 1_u64 <= b", "a + 2_u64 <= b"), true);
    out += &look("2 rows, plain", plain, true);
    out += &look("2 one step of a comparison", &apart.replace("use words times (a + 1_u64 <= b);", "use (a + 1_u64 <= b);"), true);
    out += &look("2 literal multiplicity", &apart.replace("use words times", "use 4_u64 times"), true);
    out += &look("2 no step", &apart.replace("      use words times (a + 1_u64 <= b);\n", ""), true);
    out += &look("2 fixed width", "fn probe(bits: &[u64], count: u64) -> r: unit writes(bits) contract {\n  requires count <= 1000_u64;\n} {\n  let total = 8_u64 * count;\n  if bits^.len == total {\n  } else {\n    return unit;\n  }\n  for (i in 0_u64..count) {\n    let start = 8_u64 * i;\n    set bits^[start] = 1_u64;\n  }\n  return unit;\n}\n", true);
    panic!("{out}");
}

#[test]
fn probe_e_review() {
    let mut out = String::new();
    let split = |inside: &str, after: &str| format!("fn probe(w: &Slots<u64, 8>, rest: &Slots<u64, 8>, values: &[u64], a: u64) -> result: u64 reads(values), writes(w), writes(rest) contract {{\n  requires a <= 100_u64;\n  requires values^.len == 9_u64;\n  requires rest^.len == 0_u64;\n}} {{\n  let at = a + 1_u64;\n  if at <= w^.len {{\n    split_off(source: w, index: at, destination: rest);\n{inside}  }}\n{after}}}\n");
    out += &look("11 a bound where the call did not run", &split("", "  let left = w^.len;\n  return values^[at];\n"), false);
    out += &look("11 a bound where the call ran", &split("    let left = w^.len;\n    return values^[at];\n", "  return 0_u64;\n"), false);
    out += &look("11 the joined length itself", &split("", "  let left = w^.len;\n  return values^[left];\n"), false);
    let shelf = "struct Leaf {\n  low: Array<u64, 2>;\n  high: Array<u64, 2>;\n  one: u64;\n}\n\nstruct Box1 {\n  pair: Leaf;\n}\n\nstruct Shelf {\n  pair: Leaf;\n  box1: Box1;\n}\n\n";
    for (kind, target, write, read) in [
        ("a slice, its element", "low[0_u64..2_u64]", "x^[0_u64]", "s.pair.low[0_u64]"),
        ("a slice, another element", "low[0_u64..2_u64]", "x^[0_u64]", "s.pair.low[1_u64]"),
        ("a slice, the array beside", "low[0_u64..2_u64]", "x^[0_u64]", "s.pair.high[0_u64]"),
        ("a slice, a field beside", "low[0_u64..2_u64]", "x^[0_u64]", "s.pair.one"),
        ("a slice, its length alone", "low[0_u64..2_u64]", "seen", "s.pair.low[0_u64]"),
        ("an array, its element", "low", "x^[0_u64]", "s.pair.low[0_u64]"),
        ("an array, a field beside", "low", "x^[0_u64]", "s.pair.one"),
        ("an element", "low[0_u64]", "x^", "s.pair.low[0_u64]"),
    ] {
        let two = if target.contains("..") { ",\n    invariant two: x^.len == 2_u64" } else { "" };
        let seen = if two.is_empty() { "" } else { "  let seen = 1_u64;\n" };
        out += &look(&format!("13 {kind}"), &format!("{shelf}fn probe(n: u64) -> result: u64 pure {{\n  let low = array_filled::<u64, 2>(value: 2_u64);\n  let c = Leaf(low: low, high: low, one: 2_u64);\n  let b = Box1(pair: c);\n  let s = Shelf(pair: c, box1: b);\n  let x = &s.pair.{target};\n{seen}  for (\n    i in 0_u64..n{two}\n  ) {{\n    set {write} = 0_u64;\n    set x = &s.box1.pair.{target};\n  }}\n  return 10_u64 / {read};\n}}\n"), false);
    }
    let apart = include_str!("../../../../../research/investigations/downstream-gaps/probes/07-rows-apart.wf").replace("bits: &[u64], words", "bits: &[u64], stop: u64, words");
    out += &look("2 a break before the product", &apart.replace("    let start = words * i;", "    if i == stop {\n      break;\n    }\n    let start = words * i;"), true);
    let guarded = apart.replace("  requires words <= 65536_u64;\n  requires count <= 4294967296_u64;\n", "  requires count <= bits^.len;\n").replace("  let total = words * count;\n  if bits^.len == total {\n  } else {\n    return unit;\n  }\n", "");
    let body = |test: &str| guarded.replace("    let start = words * i;\n    let end = start + words;\n    invariant within: end <= total {\n      use words times (i + 1_u64 <= count);\n    }\n    fill(out: &bits^[start..end]);\n", test);
    out += &look("2 a product in one branch, its domain not derived where the body begins", &body("    if words <= 1000_u64 {\n      if i <= 1000_u64 {\n        let start = words * i;\n        let end = start + words;\n        if end <= bits^.len {\n          fill(out: &bits^[start..end]);\n        }\n      }\n    }\n"), true);
    let pages = "fn wipe(cells: &[u64], at: u64) -> result: unit writes(cells) contract {\n  requires at < cells^.len;\n} {\n  set cells^[at] = 0_u64;\n  return unit;\n}\n\nfn stretch(window: &Paged<u64>) -> result: unit writes(window) {\n  if 0_u64 < window^.len {\n    let gone = take_back(window: window);\n  }\n  return unit;\n}\n\n";
    out += &look("7 a local slice", &format!("{pages}fn probe(cells: &[u64], n: u64) -> result: u64 writes(cells) contract {{\n  requires 4_u64 <= cells^.len;\n}} {{\n  let part = &cells^[0_u64..4_u64];\n  wipe(cells: part, at: 0_u64);\n  let seen = part^.len;\n  return seen;\n}}\n"), true);
    for (kind, read) in [("a formed page", "page^.len"), ("the page read directly", "store^.pages[0_u64].len"), ("the window", "store^.len")] {
        out += &look(&format!("7 {kind}"), &format!("{pages}fn probe(store: &Paged<u64>) -> result: u64 writes(store) contract {{\n  requires 0_u64 < store^.pages.len;\n  requires 0_u64 < store^.len;\n}} {{\n  let page = &store^.pages[0_u64];\n  let first = &store^[0_u64];\n  set first^ = 0_u64;\n  let seen = {read};\n  stretch(window: store);\n  return seen;\n}}\n"), true);
    }
    panic!("{out}");
}
