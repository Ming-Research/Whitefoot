//! [TYPE-12] the type property table of the redesigned specification beside
//! the active checker, over the conformance corpus (C11 of
//! `research/investigations/spec-redesign/SKELETON.md`).
//!
//! Every type property the active checker decides while it checks a case,
//! on a whole type or where a type is written, is recorded with what the
//! table gives for the same type (`semantic::check::property_shadow`). The
//! two agree, or the difference is one the redesign made on purpose, an
//! entry of [`EXPECTED`] that names the one cell, row membership or site it
//! changed, or the one deviation of the active checker from the active rules
//! that a decision keeps. Where such a difference decides a case's
//! rejection, the case has an entry in the verdict ledger,
//! `tests/conformance/next/ledger`.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use super::conformance_walk::{check_case, conformance_cases, over_cases};
use crate::semantic::kernel::property::recording::{Change, EXPECTED, Record, Recording};

/// The repository root.
fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the compiler package lives directly under the repository root")
}

/// A case's id: its file's stem, or its directory's name.
fn case_id(path: &Path) -> String {
    let name = if path.is_dir() {
        path.file_name()
    } else {
        path.file_stem()
    };
    name.and_then(|name| name.to_str()).unwrap_or("?").to_owned()
}

/// The text of the first `"key":"…"` string field of a JSON line; the
/// manifest's ids, kinds and rules and the ledger's ids hold no escaped
/// quote.
fn string_field<'a>(line: &'a str, key: &str) -> Option<&'a str> {
    let marker = format!("\"{key}\":\"");
    let start = line.find(&marker)? + marker.len();
    let length = line[start..].find('"')?;
    Some(&line[start..start + length])
}

/// The rule of each case the manifest expects rejected, by case id.
fn rejecting_rules() -> BTreeMap<String, String> {
    let manifest = std::fs::read_to_string(root().join("tests/conformance/manifest.jsonl"))
        .expect("the manifest reads");
    manifest
        .lines()
        .filter_map(|line| {
            let id = string_field(line, "id")?;
            let expect = &line[line.find("\"expect\":")?..];
            if string_field(expect, "kind")? != "reject" {
                return None;
            }
            Some((id.to_owned(), string_field(expect, "rule")?.to_owned()))
        })
        .collect()
}

/// Every verdict ledger entry's class, by case id.
fn ledger_classes() -> BTreeMap<String, String> {
    let directory = root().join("tests/conformance/next/ledger");
    let mut classes = BTreeMap::new();
    for entry in std::fs::read_dir(directory).expect("the ledger reads") {
        let text = std::fs::read_to_string(entry.expect("a ledger file reads").path())
            .expect("a ledger file reads");
        classes.extend(text.lines().filter_map(|line| {
            Some((
                string_field(line, "id")?.to_owned(),
                string_field(line, "class")?.to_owned(),
            ))
        }));
    }
    classes
}

/// One case's first refusal and its records, each once.
fn case_records(path: &Path) -> (Option<String>, Vec<Record>) {
    let recording = Recording::start();
    let refusal = check_case(path);
    let mut records = recording.finish();
    let mut seen = BTreeSet::new();
    records.retain(|record| seen.insert(format!("{record:?}")));
    (refusal, records)
}

/// The entry of [`EXPECTED`] that a disagreeing record is, if any.
fn expected_for(record: &Record) -> Option<usize> {
    (0..EXPECTED.len()).find(|&index| match EXPECTED[index].change {
        // Setting the one cell or row membership back to what the active
        // rules give, or applying the active checker's deviation, gives the
        // active answer.
        Change::Table(_) | Change::Active(_) => {
            record.under.get(index) == Some(&Some(record.old))
        }
        Change::Site {
            question,
            type_prefix,
            admitted,
        } => {
            record.question == question
                && record.refused.as_ref().is_some_and(|(part, place)| {
                    part.starts_with(type_prefix) && !admitted.contains(place)
                })
        }
    })
}

/// One record of one case, for the lists below.
fn line(case: &str, record: &Record) -> String {
    format!(
        "{case}\t{:?}\t{}\t{}old {} new {:?}{}",
        record.question,
        record.ty,
        record
            .site
            .as_deref()
            .map(|site| format!("at {site}\t"))
            .unwrap_or_default(),
        record.old,
        record.new,
        record
            .refused
            .as_ref()
            .map(|(part, place)| format!("\trefused {part} at {place:?}"))
            .unwrap_or_default()
    )
}

/// [TYPE-12] every type property the active checker decides on a type a
/// conformance case forms, accepted or stopped, the type property table
/// gives alike, except where an entry of [`EXPECTED`] names the one cell, row
/// membership or site whose change the redesign made, or the active
/// checker's deviation: setting that cell or membership back to the active
/// rules' value, or applying that deviation, must give the active answer,
/// and every entry must excuse some record. A case whose manifest rejection
/// such a difference decides has a verdict ledger entry, and every
/// `property-cell` entry of the ledger is such a case. The test prints
/// the records compared and the differences excused, by question, for the
/// research record.
#[test]
fn every_type_property_the_active_checker_decides_the_table_gives_or_the_redesign_changed() {
    let cases = conformance_cases(|path| {
        path.is_dir() || path.extension().is_some_and(|extension| extension == "wf")
    });
    assert!(cases.len() > 1000, "the corpus is read: {} cases", cases.len());
    let results = over_cases(&cases, case_records);
    let rejecting = rejecting_rules();
    let ledger = ledger_classes();
    let mut used = vec![0_usize; EXPECTED.len()];
    let mut compared = BTreeMap::<String, (usize, usize)>::new();
    let mut unexcused = BTreeMap::<String, BTreeSet<String>>::new();
    let mut unresolved = Vec::new();
    let mut owed = BTreeSet::new();
    let mut decided = BTreeSet::new();
    let mut decided_cases = BTreeSet::new();
    for (path, (refusal, records)) in &results {
        let case = case_id(path);
        for record in records {
            let counts = compared.entry(format!("{:?}", record.question)).or_default();
            counts.0 += 1;
            let Some(new) = record.new else {
                unresolved.push(line(&case, record));
                continue;
            };
            if new == record.old {
                continue;
            }
            counts.1 += 1;
            let Some(entry) = expected_for(record) else {
                unexcused
                    .entry(format!("{:?}", record.question))
                    .or_default()
                    .insert(line(&case, record));
                continue;
            };
            used[entry] += 1;
            // The difference decides the case's rejection when the case is
            // rejected by a rule that reads the property and the rejection
            // names the type or the part refused.
            let names = |text: &str| {
                text.contains(&record.ty)
                    || record
                        .refused
                        .as_ref()
                        .is_some_and(|(part, _)| text.contains(part.as_str()))
            };
            if let (Some(rule), Some(refusal)) = (rejecting.get(&case), refusal)
                && record.question.rules().contains(&rule.as_str())
                && names(refusal.as_str())
            {
                decided.insert(format!("{case}\t{}\t{}", EXPECTED[entry].name, line(&case, record)));
                decided_cases.insert(case.clone());
                if !ledger.contains_key(&case) {
                    owed.insert(case.clone());
                }
            }
        }
    }
    println!("## records compared, and those the table answers otherwise, by question");
    for (question, (records, differences)) in &compared {
        println!("{question}\t{records}\t{differences}");
    }
    println!("## differences excused, by entry");
    for (expected, count) in EXPECTED.iter().zip(&used) {
        println!("{}\t{count}\t{}", expected.name, expected.ground);
    }
    println!("## cases whose rejection a difference decides: {}", decided.len());
    for entry in &decided {
        println!("{entry}");
    }
    // A property-cell entry no difference decides is stale, or its case's
    // records were lost.
    let unbacked = ledger
        .iter()
        .filter(|(case, class)| *class == "property-cell" && !decided_cases.contains(*case))
        .map(|(case, _)| case.clone())
        .collect::<Vec<_>>();
    let unused = EXPECTED
        .iter()
        .zip(&used)
        .filter(|(_, count)| **count == 0)
        .map(|(expected, _)| expected.name)
        .collect::<Vec<_>>();
    // The first lines of each question's unexcused differences.
    let unexcused_lines = unexcused
        .iter()
        .map(|(question, lines)| {
            let first = lines.iter().take(12).cloned().collect::<Vec<_>>();
            format!("{question}: {}\n{}", lines.len(), first.join("\n"))
        })
        .collect::<Vec<_>>();
    unresolved.sort();
    unresolved.dedup();
    assert!(
        unexcused.is_empty()
            && unresolved.is_empty()
            && unused.is_empty()
            && owed.is_empty()
            && unbacked.is_empty(),
        "records the table answers otherwise with no expected difference, by question:\n{}\n{} records the table cannot read:\n{}\nexpected differences that excuse no record: {unused:?}\ncases whose rejection a difference decides with no ledger entry: {owed:?}\nproperty-cell ledger entries whose case no difference decides: {unbacked:?}",
        unexcused_lines.join("\n"),
        unresolved.len(),
        unresolved.iter().take(30).cloned().collect::<Vec<_>>().join("\n"),
    );
    assert!(
        compared.values().map(|(records, _)| records).sum::<usize>() > 1000,
        "the corpus forms types: {compared:?}"
    );
}
