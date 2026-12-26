//! A throw-away survey of the range clauses the draft admits.
use super::{MAIN, judge};
use crate::RuleSet;
use crate::semantic::draft_decisions::decisions;

fn said(name: &str, items: &str) {
    let source = format!("{items}{MAIN}");
    let (verdict, made) = decisions(|| judge(&source, RuleSet::Draft));
    let text = verdict.err().map_or_else(|| "ACCEPTED".to_owned(), |f| f.to_string().lines().take(14).collect::<Vec<_>>().join(" ~ "));
    let made = made.iter().filter(|(n, _)| n.starts_with("probe") || n.starts_with("need")).map(|(n, d)| format!("{n}={d:?}")).collect::<Vec<_>>().join("; ");
    println!("@@ {name} :: {} :: {}", made.chars().take(200).collect::<String>(), text.chars().take(900).collect::<String>());
}

#[test]
fn survey_2126() {
    for (name, atom, body) in [
        ("or", "bor(b^.row[k] == 0_u64, b^.row[k] == 1_u64)", "  invariant small: b.row[2_u64] <= 1_u64;\n  return 0_u64;\n"),
        ("or false", "bor(b^.row[k] == 0_u64, b^.row[k] == 1_u64)", "  invariant small: b.row[2_u64] <= 0_u64;\n  return 0_u64;\n"),
        ("and", "band(b^.row[k] <= 2_u64, b^.row[k] <= 1_u64)", "  invariant small: b.row[2_u64] <= 1_u64;\n  return 0_u64;\n"),
        ("defined", "b^.row[k] +defined 9_u64", "  let one = b.row[2_u64];\n  return one + 9_u64;\n"),
        ("row", "imin(b^.row[k], 9_u64) <= 4_u64", "  return 0_u64;\n"),
    ] {
        said(&format!("type {name}"), &format!("struct Bits {{\n  row: Array<u64, 4>;\n  invariant(b): forall bits(k in 0_u64..4_u64): {atom};\n}}\n\nfn probe(b: Bits) -> r: u64 pure {{\n{body}}}\n"));
        said(&format!("generic type {name}"), &format!("struct Bits<T: copy> {{\n  tag: T;\n  row: Array<u64, 4>;\n  invariant(b): forall bits(k in 0_u64..4_u64): {atom};\n}}\n\nfn probe(b: Bits<u8>) -> r: u64 pure {{\n{body}}}\n"));
    }
    for (name, atom) in [("or", "bor(v[k] == 0_u64, v[k] == 1_u64)"), ("defined", "v[k] +defined 9_u64"), ("scaled defined", "v[k] *defined n"), ("row", "imin(v[k], n) <= 4_u64"), ("unequal product", "bor(n * k == 0_u64, v[k] == 1_u64)")] {
        said(&format!("generic {name}"), &format!("fn need<const n: u64>(v: Array<u64, n>) -> r: unit pure contract {{\n  requires forall each(k in 0_u64..n): {atom};\n}} {{\n  return unit;\n}}\n\nfn probe<const n: u64>(v: Array<u64, n>) -> r: unit pure contract {{\n  requires forall each(k in 0_u64..n): {atom};\n}} {{\n  need::<n>(v: v);\n  return unit;\n}}\n"));
    }
}
