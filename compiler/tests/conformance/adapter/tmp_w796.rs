//! Temporary, for #796: what the draft's rules give each ledger entry that
//! misses its target, in full, and every manifest case of the ENT, MSR,
//! CALL, GIVE, OP and SET families against its target in the overlay (the
//! ledger's target, else the manifest's), to sort the differences by cause.
//! Run by the temporary workflow `tmp-w796.yml`; both are deleted before the
//! full check.

use super::*;

/// What the draft's rules give the case, in full.
fn said(result: &Result<(), CompilationFailure>) -> String {
    match result {
        Ok(()) => "accepted".to_owned(),
        Err(failure) => failure.to_string(),
    }
}

fn directory(new_case: bool) -> PathBuf {
    if new_case {
        corpus::corpus_directory().join("next").join("cases")
    } else {
        corpus::corpus_directory().join("cases")
    }
}

#[test]
fn tmp_w796_each_ledger_miss_in_full() {
    let entries = ledger();
    let map = rule_map();
    let mut missed = 0;
    for entry in &entries {
        let Some((target, span)) = &entry.target else {
            continue;
        };
        let result = check_under_draft(&directory(entry.new_case), &entry.id);
        let reached = match &result {
            Ok(()) => Verdict::Accept,
            Err(failure) => failure_verdict(failure),
        };
        if matched(target, *span, &reached, &map) {
            continue;
        }
        missed += 1;
        println!("=== MISS {} want {target:?}\n{}\n", entry.id, said(&result));
    }
    println!("=== {missed} ledger entries miss their target");
}

/// Whether a rejection citing `reached` is one citing `wanted`, either id
/// being an active one the rule map carries to the other.
fn same_rule(reached: &str, wanted: &str, map: &RuleMap) -> bool {
    reached == wanted
        || map.get(wanted).is_some_and(|to| to.contains(reached))
        || map.get(reached).is_some_and(|to| to.contains(wanted))
}

#[test]
fn tmp_w796_six_families_against_the_overlay() {
    const FAMILIES: [&str; 6] = ["ENT", "MSR", "CALL", "GIVE", "OP", "SET"];
    let map = rule_map();
    let ledger = ledger()
        .into_iter()
        .map(|entry| (entry.id.clone(), entry))
        .collect::<BTreeMap<_, _>>();
    let manifest = std::fs::read_to_string(corpus::corpus_directory().join("manifest.jsonl"))
        .expect("the manifest reads");
    let mut counts: BTreeMap<&str, (usize, usize)> = BTreeMap::new();
    for line in manifest
        .lines()
        .filter(|line| !line.trim().is_empty() && !line.trim_start().starts_with('#'))
    {
        let value = json::parse(line).expect("a manifest line parses");
        let id = value.get("id").and_then(Value::string).expect("an id").to_owned();
        let Some(first) = value
            .get("rules")
            .and_then(Value::array)
            .and_then(|rules| rules.first())
            .and_then(Value::string)
        else {
            continue;
        };
        let Some(family) = FAMILIES
            .iter()
            .find(|family| first.strip_prefix(**family).is_some_and(|rest| rest.starts_with('-')))
        else {
            continue;
        };
        let (target, from_ledger) = match ledger.get(&id) {
            Some(entry) => match &entry.target {
                Some((target, _)) => (target.clone(), true),
                None => continue,
            },
            None => (
                corpus::expectation(value.get("expect").expect("an expectation")).expect("it reads"),
                false,
            ),
        };
        let result = check_under_draft(&directory(false), &id);
        let reached = match &result {
            Ok(()) => Verdict::Accept,
            Err(failure) => failure_verdict(failure),
        };
        let agrees = match (&target, &reached) {
            (Expectation::Accept | Expectation::Run(_), Verdict::Accept) => true,
            (Expectation::Reject(rule), Verdict::Reject(reached)) => {
                reached.len() == 1 && reached[0].rule.as_deref().is_some_and(|cited| same_rule(cited, rule, &map))
            }
            (Expectation::RejectDiagnostics(expected), Verdict::Reject(reached)) => {
                expected.len() == reached.len()
                    && expected.iter().zip(reached).all(|(expected, reached)| {
                        reached.rule.as_deref().is_some_and(|cited| same_rule(cited, &expected.rule, &map))
                    })
            }
            (Expectation::Unsupported, Verdict::Unsupported(_)) => true,
            _ => false,
        };
        let count = counts.entry(family).or_default();
        count.0 += 1;
        if !agrees {
            count.1 += 1;
            println!(
                "=== DIFF {family} {id} want {target:?} ({}) \n{}\n",
                if from_ledger { "ledger" } else { "manifest" },
                said(&result)
            );
        }
    }
    for (family, (cases, differences)) in &counts {
        println!("=== {family}: {cases} cases, {differences} differ from the overlay");
    }
}
