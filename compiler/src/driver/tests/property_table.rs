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
//! rejection, the case is in [`LEDGER_OWED`].

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::path::Path;

use crate::semantic::kernel::property::recording::{Change, EXPECTED, Record};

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
/// manifest's ids, kinds and rules hold no escaped quote.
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

/// The cases whose manifest rejection a difference decides, each with the
/// name of the entry of [`EXPECTED`] whose difference decides it. Their
/// verdicts change under the draft's rules, so each belongs in the verdict
/// ledger, `tests/conformance/next/ledger/t4.jsonl`. The ledger's check holds
/// an entry to its target under the draft's front end, which reads no type
/// property cell yet, so #484 moves these cases into the ledger once one
/// does; their targets under the draft are in
/// `research/investigations/type-property-table/DESIGN.md` section 15.
const LEDGER_OWED: &[(&str, &str)] = &[
    ("const2-neg-enum-not-const-eligible", "an enum's Placement"),
    ("type9-neg-map-box-content", "a map's places"),
    ("type9-neg-map-entry-value", "a map's places"),
    ("type9-neg-map-field", "a map's places"),
    ("type9-neg-map-type-argument-in-a-result", "a map's places"),
];

/// Each distinct property in a case, at its first occurrence.
fn unique_properties(records: &[Record]) -> impl Iterator<Item = &Record> {
    let mut seen = HashSet::new();
    records.iter().filter(move |record| seen.insert(*record))
}

#[test]
fn property_reader_keeps_the_first_original_of_each_distinct_record_in_each_case() {
    use std::borrow::Borrow;

    use crate::semantic::kernel::property::{Place, recording::Question};

    let original = Record {
        question: Question::Placement,
        ty: "Bool".to_owned(),
        site: Some("a site".to_owned()),
        refused: Some(("part".to_owned(), Place::Value)),
        old: false,
        new: Some(true),
        under: vec![Some(false), None],
    };
    let records = [
        original.clone(),
        original.clone(),
        Record { question: Question::Copy, ..original.clone() },
        Record { ty: "u8".to_owned(), ..original.clone() },
        Record { site: None, ..original.clone() },
        Record { refused: Some(("part".to_owned(), Place::Reference)), ..original.clone() },
        Record { old: true, ..original.clone() },
        Record { new: None, ..original.clone() },
        Record { under: vec![None, Some(false)], ..original.clone() },
        original.clone(),
    ];

    for (case, expected) in [
        (&records[..], &[0, 2, 3, 4, 5, 6, 7, 8][..]),
        (&records[1..3], &[0, 1][..]),
    ] {
        let distinct = unique_properties(case).collect::<Vec<_>>();
        assert_eq!(distinct.len(), expected.len(), "all unequal records survive");
        for (record, &index) in distinct.iter().zip(expected) {
            assert!(
                std::ptr::eq(Borrow::<Record>::borrow(record), &case[index]),
                "the first original record at index {index} survives in input order"
            );
        }
    }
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
/// and every entry must excuse some record. The cases whose manifest
/// rejection such a difference decides are exactly [`LEDGER_OWED`], each with
/// the entry that decides it. The test prints
/// the records compared and the differences excused, by question, for the
/// research record.
#[test]
fn every_type_property_the_active_checker_decides_the_table_gives_or_the_redesign_changed() {
    // The one shared check of every case.
    let corpus = super::kernel_corpus::corpus();
    assert!(corpus.len() > 1000, "the corpus is read: {} cases", corpus.len());
    use std::io::Write;
    let trace_path = std::env::var_os("WF_PROPERTY_TRACE").unwrap();
    let mut trace = std::io::BufWriter::new(std::fs::File::create(trace_path).unwrap());
    let original = std::env::var_os("WF_ORIGINAL_PROPERTY").is_some();
    let rejecting = rejecting_rules();
    let mut used = vec![0_usize; EXPECTED.len()];
    let mut compared = BTreeMap::<String, (usize, usize)>::new();
    let mut unexcused = BTreeMap::<String, BTreeSet<String>>::new();
    let mut unresolved = Vec::new();
    let mut decided = BTreeSet::new();
    let mut decided_cases = BTreeSet::new();
    for records in corpus {
        let case = case_id(&records.case);
        let refusal = records.refusal.as_deref();
        writeln!(trace, "case {:?} refusal {:?} relation={} state={} permission={}",
            records.case, records.refusal, records.relations.len(), records.states.len(),
            records.permissions.len()).unwrap();
        for record in &records.properties {
            writeln!(trace, "raw {record:?}").unwrap();
        }
        let owned;
        let distinct: Box<dyn Iterator<Item = &Record>> = if original {
            let mut records = records.properties.clone();
            let mut seen = BTreeSet::new();
            records.retain(|record| seen.insert(format!("{record:?}")));
            owned = records;
            Box::new(owned.iter())
        } else {
            Box::new(unique_properties(&records.properties))
        };
        for record in distinct {
            writeln!(trace, "distinct {record:?}").unwrap();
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
                && names(refusal)
            {
                decided.insert(format!("{case}\t{}\t{}", EXPECTED[entry].name, line(&case, record)));
                decided_cases.insert((case.clone(), EXPECTED[entry].name.to_owned()));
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
    // A decided case the list lacks is owed to the ledger unseen; a listed
    // case no difference decides is stale, or its case's records were lost.
    let listed = LEDGER_OWED
        .iter()
        .map(|(case, entry)| ((*case).to_owned(), (*entry).to_owned()))
        .collect::<BTreeSet<_>>();
    let unlisted = decided_cases.difference(&listed).collect::<Vec<_>>();
    let undecided = listed.difference(&decided_cases).collect::<Vec<_>>();
    writeln!(trace, "counts {compared:?} exceptions {used:?} decided {decided:?}").unwrap();
    writeln!(trace, "ledger {decided_cases:?} unlisted {unlisted:?} undecided {undecided:?}").unwrap();
    trace.flush().unwrap();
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
            && unlisted.is_empty()
            && undecided.is_empty(),
        "records the table answers otherwise with no expected difference, by question:\n{}\n{} records the table cannot read:\n{}\nexpected differences that excuse no record: {unused:?}\ncases whose rejection a difference decides that LEDGER_OWED lacks: {unlisted:?}\nLEDGER_OWED cases no such difference decides: {undecided:?}",
        unexcused_lines.join("\n"),
        unresolved.len(),
        unresolved.iter().take(30).cloned().collect::<Vec<_>>().join("\n"),
    );
    assert!(
        compared.values().map(|(records, _)| records).sum::<usize>() > 1000,
        "the corpus forms types: {compared:?}"
    );
}
