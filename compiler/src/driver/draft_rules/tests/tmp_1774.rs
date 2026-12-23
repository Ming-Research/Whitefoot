//! Temporary (#1774): prints what both rule sets say of the programs the item
//! reports, and every separation question of the corpus.

use super::{MAIN, judge};
use crate::RuleSet;
use crate::semantic::draft_decisions::decisions;
use crate::semantic::kernel::relation::recording::Recording as Relations;

const APPEND: &str = "    let fresh = slots_new::<u8, 8>();\n    place_back(window: rows, value: move fresh);\n";

fn programs() -> Vec<(&'static str, String)> {
    let row = |requires: &str, ensures: &str, body: &str| {
        format!(
            "fn append_row(rows: &Slots<Slots<u8, 8>, 4>, i: u64) -> r: Option<u64> writes(rows.next), writes(rows.len) contract {{\n  requires rows^.len < rows^.cap;\n{requires}  ensures {ensures};\n}} {{\n{body}}}\n{MAIN}"
        )
    };
    let flat = APPEND.replace("    ", "  ");
    let entry = "when Some(value: v): v <= entry(rows)^[i].len";
    let some = "    return Some<u64>(value: 0_u64);\n";
    let none = "  return None<u64>();\n";
    let nested = |requires: &str, ensures: &str| {
        format!(
            "fn probe(a: &[Slots<u8, 8>], b: &[Slots<u8, 8>], i: u64) -> r: u64 pure contract {{\n  requires i < b^.len;\n{requires}{ensures}}} {{\n  return 0_u64;\n}}\n{MAIN}"
        )
    };
    let page = |requires: &str| {
        format!("fn page_width(p: &Paged<u64>, k: u64) -> r: u64 pure contract {{\n{requires}  ensures r <= p^.pages[k].len;\n}} {{\n  return 0_u64;\n}}\n{MAIN}")
    };
    let pair = "fn both(a: &u64, b: &u64) -> r: unit writes(a), writes(b) {\n  set a^ = 1_u64;\n  set b^ = 2_u64;\n  return unit;\n}\n\n";
    let two = |body: &str| {
        format!("{pair}fn probe(cells: &Array<u64, 8>, i: u64, j: u64) -> r: unit writes(cells) contract {{\n  requires i < 8_u64;\n  requires j < 8_u64;\n}} {{\n{body}  return unit;\n}}\n{MAIN}")
    };
    let both = "    let done = both(a: &cells^[i], b: &cells^[j]);\n";
    let kept = |guard: &str| {
        format!("fn probe(rows: &Array<Slots<u8, 8>, 4>, i: u64, j: u64) -> r: u64 writes(rows) contract {{\n  requires i < 4_u64;\n  requires j < 4_u64;\n}} {{\n  let row = &rows^[i];\n{guard}    let fresh = slots_new::<u8, 8>();\n    set rows^[j] = move fresh;\n    return row^.len;\n  }}\n  return 0_u64;\n}}\n{MAIN}")
    };
    vec![
        ("fn9 pos: guard around", row("", entry, &format!("  if i < rows^.len {{\n{APPEND}{some}  }}\n{none}"))),
        ("fn9 neg: unguarded", row("", entry, &format!("  if rows^.len > 0_u64 {{\n{APPEND}{some}  }}\n{none}"))),
        ("O5985: saved comparison", row("", entry, &format!("  let inside = i < rows^.len;\n{flat}  if inside {{\n{some}  }}\n{none}"))),
        ("saved after the append", row("", entry, &format!("{flat}  let inside = i < rows^.len;\n  if inside {{\n{some}  }}\n{none}"))),
        ("ordinary read at the exit", row("", "when Some(value: v): v <= rows^[i].len", &format!("{flat}  let inside = i < rows^.len;\n  if inside {{\n{some}  }}\n{none}"))),
        ("range end entry, bounded", row("  requires i < rows^.len;\n", "forall low(j in 0_u64..entry(rows^[i].len)): j < 8_u64", &format!("{flat}{none}"))),
        ("range end entry, unbounded", row("", "forall low(j in 0_u64..entry(rows^[i].len)): j < 8_u64", &format!("{flat}{none}"))),
        ("range end entry plain, bounded", row("  requires i < rows^.len;\n", "forall low(j in 0_u64..entry(rows)^[i].len): j < 8_u64", &format!("{flat}{none}"))),
        ("page length, bounded", page("  requires k < p^.pages.len;\n")),
        ("page length, unbounded", page("")),
        ("nested requires, bounded", nested("  requires b^[i].len < a^.len;\n  requires a^[b^[i].len].len <= 3_u64;\n", "")),
        ("nested requires, unbounded", nested("  requires a^[b^[i].len].len <= 3_u64;\n", "")),
        ("nested ensures, bounded", nested("  requires b^[i].len < a^.len;\n", "  ensures r <= a^[b^[i].len].len;\n")),
        ("nested ensures, unbounded", nested("", "  ensures r <= a^[b^[i].len].len;\n")),
        ("nested local invariant", nested("  requires b^[i].len < a^.len;\n", "").replace("  return 0_u64;\n}\n\nfn main", "  invariant low: 0_u64 <= a^[b^[i].len].len;\n  return 0_u64;\n}\n\nfn main")),
        ("measure subscript in requires", nested("  requires 0_u64 <= a^[b^.len].len;\n", "")),
        ("element subscript in requires", format!("fn probe(a: &[Slots<u8, 8>], at: &[u64], i: u64) -> r: u64 pure contract {{\n  requires i < at^.len;\n  requires at^[i] < a^.len;\n  requires a^[at^[i]].len <= 3_u64;\n}} {{\n  return 0_u64;\n}}\n{MAIN}")),
        ("element field in ensures", format!("struct Row {{\n  count: u64;\n  tag: u64;\n}}\n\nfn probe(rows: &Array<Row, 4>, i: u64) -> r: u64 pure contract {{\n  requires i < 4_u64;\n  ensures r <= rows^[i].count;\n}} {{\n  return 0_u64;\n}}\n{MAIN}")),
        ("EFF-5 guard", two(&format!("  if i != j {{\n{both}  }}\n"))),
        ("EFF-5 saved guard", two(&format!("  let distinct = i != j;\n  if distinct {{\n{both}  }}\n"))),
        ("EFF-5 unguarded", two(&both.replace("    ", "  "))),
        ("EFF-5 joined argument", two("  let at = &cells^[0_u64];\n  if i < 3_u64 {\n    set at = &cells^[1_u64];\n  }\n  if j > 4_u64 {\n    let done = both(a: at, b: &cells^[j]);\n  }\n")),
        ("REF-2 guard", kept("  if i != j {\n")),
        ("REF-2 saved guard", kept("  let distinct = i != j;\n  if distinct {\n")),
        ("REF-2 captured in an arm", format!("fn probe(rows: &Array<Slots<u8, 8>, 4>, i: u64, j: u64) -> r: u64 writes(rows) contract {{\n  requires i < 4_u64;\n  requires j < 4_u64;\n  requires i != j;\n}} {{\n  let row = &rows^[i];\n  if i < 2_u64 {{\n    set row = &rows^[i];\n  }}\n  let fresh = slots_new::<u8, 8>();\n  set rows^[j] = move fresh;\n  return row^.len;\n}}\n{MAIN}")),
        ("OP-11 rows", format!("fn probe(rows: &Array<Array<u64, 4>, 4>, i: u64, j: u64) -> r: unit writes(rows) contract {{\n  requires i < 4_u64;\n  requires j < 4_u64;\n}} {{\n  swap(first: &rows^[i], second: &rows^[j]);\n  return unit;\n}}\n{MAIN}")),
    ]
}

#[test]
fn tmp_1774_programs() {
    for (name, source) in programs() {
        for rules in [RuleSet::Active, RuleSet::Draft] {
            println!("PROGRAM {name} [{rules:?}]");
            let recording = Relations::start();
            let (verdict, made) = decisions(|| judge(&source, rules));
            let formed = recording.finish();
            match verdict {
                Ok(()) => println!("  ACCEPT"),
                Err(failure) => println!("  {}", failure.to_string().replace('\n', "\n  ")),
            }
            for (function, decision) in made.iter().filter(|(function, _)| function != "main") {
                println!("  decision {function}: {decision:?}");
            }
            if rules == RuleSet::Draft {
                for record in &formed {
                    if record.spelling.contains('[') {
                        println!("  formed `{}` old {:?} new ok={}", record.spelling, record.old, record.new.is_ok());
                    }
                }
            }
        }
    }
}

#[test]
fn tmp_1774_separations() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).parent().expect("root");
    for (directory, rules) in [
        ("tests/conformance/cases", RuleSet::Draft),
        ("tests/conformance/next/cases", RuleSet::Draft),
        ("tests/programs", RuleSet::Draft),
    ] {
        let mut paths = std::fs::read_dir(root.join(directory)).expect("reads").map(|entry| entry.expect("entry").path()).collect::<Vec<_>>();
        paths.sort();
        for path in paths {
            if path.extension().is_none_or(|extension| extension != "wf") {
                continue;
            }
            let Ok(source) = std::fs::read_to_string(&path) else { continue };
            eprintln!("CASE\t{directory}\t{}", path.file_name().and_then(|name| name.to_str()).unwrap_or("?"));
            let _ = judge(&source, rules);
        }
    }
}
