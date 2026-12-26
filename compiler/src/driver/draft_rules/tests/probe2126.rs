//! A throw-away survey of the range clauses the draft admits.
use super::contract_subscript_corners::laid_out;
use super::{MAIN, judge};
use crate::RuleSet;
use crate::semantic::draft_decisions::decisions;
use crate::semantic::kernel::tallies::{Counting, Tally};

fn said(name: &str, items: &str) {
    let source = format!("{items}{MAIN}");
    let (verdict, made) = decisions(|| judge(&source, RuleSet::Draft));
    let text = verdict.err().map_or_else(|| "ACCEPTED".to_owned(), |f| f.to_string().lines().take(14).collect::<Vec<_>>().join(" ~ "));
    let made = made.iter().filter(|(n, _)| n.starts_with("probe") || n.starts_with("need")).map(|(n, d)| format!("{n}={d:?}")).collect::<Vec<_>>().join("; ");
    println!("@@ {name} :: {} :: {}", made.chars().take(200).collect::<String>(), text.chars().take(900).collect::<String>());
}

#[test]
fn survey_2126() {
    for (name, clause) in [
        ("k defined", "k +defined high"),
        ("k imin", "imin(k, high) <= 4_u64"),
        ("k wrap", "cvt.wrap::<u64, u8>(k) <= 4_u8"),
        ("k imin alone", "imin(k, k) <= 4_u64"),
        ("k cvt defined", "cvt.defined::<u64, u8>(k)"),
        ("k conversion", "v^[k] <= cvt::<u8, u64>(k)"),
        ("k widening same", "v^[k] <= cvt::<u64, u64>(k)"),
        ("k plus one defined", "k + 1_u64 <= high"),
        ("k product", "v^[k] <= 2_u64 * k"),
    ] {
        said(name, &format!("fn probe(v: &[u64], high: u64) -> r: unit pure contract {{\n  requires forall each(k in 0_u64..v^.len): {clause};\n}} {{\n  return unit;\n}}\n"));
    }
    for (name, atom) in [("or", "bor(v^[q] == 0_u64, v^[q] == 1_u64)"), ("defined", "v^[q] +defined high"), ("row", "imin(v^[q], high) <= 4_u64")] {
        said(&format!("loop {name}"), &format!("fn probe(v: &[u64], high: u64) -> r: unit writes(v) contract {{\n  requires high <= 4_u64;\n  ensures forall done(q in 0_u64..v^.len): {atom};\n}} {{\n  let count = v^.len;\n  for (\n    k in 0_u64..count,\n    invariant forall kept(q in 0_u64..k): {atom}\n  ) {{\n    set v^[k] = 1_u64;\n  }}\n  return unit;\n}}\n"));
    }
    for (name, atom, body) in [
        ("or", "bor(b.row[k] == 0_u64, b.row[k] == 1_u64)", "  invariant small: b.row[2_u64] <= 1_u64;\n  return 0_u64;\n"),
        ("defined", "b.row[k] +defined 9_u64", "  let one = b.row[2_u64];\n  return one + 9_u64;\n"),
    ] {
        said(&format!("type {name}"), &format!("struct Bits {{\n  public readonly row: Array<u64, 4>;\n  invariant (b): forall bits(k in 0_u64..4_u64): {atom};\n}}\n\nfn probe(b: Bits) -> r: u64 pure {{\n{body}}}\n").replace("invariant (b)", "invariant(b)"));
    }
    // What the disjunctions of one clause cost, as facts and as the goal.
    for how in ["conclusions", "guards", "members", "nested", "clauses"] {
        for count in [1_usize, 2, 4, 8, 16] {
            let ways = |at: usize| format!("bor(v^[k] == {at}_u64, w^[k] == {at}_u64)");
            let clause = match how {
                "conclusions" => format!("  requires forall each(k in 0_u64..v^.len): {};\n", (0..count).map(ways).collect::<Vec<_>>().join(", ")),
                "guards" => format!("  requires forall each(k in 0_u64..v^.len) when {}: v^[k] <= 9_u64;\n", (0..count).map(ways).collect::<Vec<_>>().join(", ")),
                "members" => format!("  requires forall each(k in 0_u64..v^.len): {};\n", (0..count).fold("v^[k] == 99_u64".to_owned(), |all, at| format!("bor({all}, v^[k] == {at}_u64)"))),
                "nested" => format!("  requires forall each(k in 0_u64..v^.len): {};\n", (0..count).fold("v^[k] == 99_u64".to_owned(), |all, at| if at % 2 == 0 { format!("band({all}, w^[k] <= {at}_u64)") } else { format!("bor({all}, v^[k] == {at}_u64)") })),
                _ => (0..count).map(|at| format!("  requires forall each{at}(k in 0_u64..v^.len): {};\n", ways(at))).collect::<String>(),
            };
            let head = "v: &[u64], w: &[u64]";
            let lens = "  requires v^.len == w^.len;\n";
            let source = format!("fn need({head}) -> r: unit pure contract {{\n{lens}{clause}}} {{\n  return unit;\n}}\n\nfn probe({head}) -> r: unit pure contract {{\n{lens}{clause}}} {{\n  need(v: v, w: w);\n  return unit;\n}}\n{MAIN}");
            let source = laid_out(&source);
            let counting = Counting::start();
            let start = std::time::Instant::now();
            let verdict = judge(&source, RuleSet::Draft);
            println!("@@ cost {how} {count} :: term {} walk {} us {} :: {}", counting.of(Tally::Term), counting.of(Tally::Walk), start.elapsed().as_micros(), verdict.err().map_or_else(|| "ACCEPTED".to_owned(), |f| f.to_string().lines().take(6).collect::<Vec<_>>().join(" ~ ")));
        }
    }
}
