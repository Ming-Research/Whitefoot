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
        // A coverage annotation carries `covered_by` in place of an id.
        let Some(id) = value.get("id").and_then(Value::string).map(str::to_owned) else {
            continue;
        };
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

/// The ready lines of the C4 rows of T1 section 4, the C2/C4 row of T2
/// section 9, the T3 rows reached by the C2, C3 and C4 blocks and the C4
/// lines of T5 section 4, each judged as the ledger would judge it.
#[test]
fn tmp_w796_ready_lines_under_the_draft_rules() {
    const IDS: &[&str] = &[
        // T1, section 4.
        "msr3-neg-a-rebind-carries-the-run-and-not-its-elements",
        "msr3-neg-a-boundary-row-carries-no-measure-through-the-slot",
        "call4-neg-result-field-stored-in-array-element",
        "ent1-neg-generic-transitive-callee-postconditions",
        "ent5-neg-grow-rebound-reference-origin",
        "call4-neg-indexed-writable-set-result",
        "ent2-neg-placement-indexed-writable-field",
        "ent2-neg-placement-range-writable-field",
        "ent2-neg-placement-page-writable-field",
        "ent2-neg-placement-segment-writable-field",
        "ent2-neg-placement-entries-writable-payload-field",
        "ent2-neg-placement-moved-owned-integer-field",
        "ent2-neg-indexed-writable-goal-datum",
        "ent2-neg-indexed-aggregate-goal-datum",
        "ent2-neg-range-alias-rebound-before-read",
        "ent6-neg-field-image-element-field",
        "ent2-neg-counted-subscript-endpoint",
        "ent2-neg-writable-field-below-subscript-endpoint",
        "ent2-neg-element-offset-readonly-field-endpoint",
        "state3-pos-a-write-under-another-outer-subscript-keeps-the-fact",
        "state3-pos-a-swap-of-two-boxed-windows-carries-the-length-bound",
        "call6-pos-a-returned-call-is-the-callee-s-value",
        "msr3-pos-a-rebound-parameter-keeps-its-entry-value",
        "state3-pos-a-result-held-in-a-field-keeps-its-routed-fact",
        "state3-pos-a-result-held-in-an-element-keeps-its-routed-fact",
        "ent5-pos-header-frozen-flat-certificate-deleted",
        "ent5-pos-header-frozen-nested-certificate-deleted",
        "ent5-pos-header-frozen-nested-release-certificate-deleted",
        "ent5-pos-header-real-boundary-certificate-deleted",
        "msr4-pos-shift-quotient-digit-stored-as-byte-certificate-deleted",
        // T2, section 9.
        "range2-neg-exposed-binding-atomic",
        // T5, section 4.
        "op11-pos-swap-carries-the-length-bound",
        "op17-pos-bitwise-not-mirrors-its-operand",
        "op17-pos-disequality-scales-through-a-product",
        "op17-pos-negation-mirrors-its-operand",
        "op17-pos-remainder-by-constant-rebuilds-its-operand",
        "op17-pos-saturating-product-not-below-operand",
        "op17-pos-quotient-bound-from-a-later-guard",
        "op17-pos-reinterpret-wraps-by-a-constant",
    ];
    let records = corpus::corpus_directory()
        .parent()
        .expect("the tests directory")
        .parent()
        .expect("the repository")
        .join("research/investigations/spec-redesign");
    let t3 = std::fs::read_to_string(records.join("T3-TARGETS.md")).expect("T3 reads");
    let t3_ids: Vec<String> = t3
        .lines()
        .filter(|line| line.ends_with("| C2 state, C3 derivation and C4 fact sources |"))
        .filter_map(|line| line.split('`').nth(1).map(str::to_owned))
        .collect();
    let mut lines = BTreeMap::new();
    for file in ["T1-TARGETS.md", "T2-TARGETS.md", "T3-READY-LINES.jsonl", "T5-TARGETS.md"] {
        let text = std::fs::read_to_string(records.join(file)).expect("a record reads");
        for line in text.lines().filter(|line| line.starts_with("{\"id\": ")) {
            let value = json::parse(line).expect("a ready line parses");
            let id = value.get("id").and_then(Value::string).expect("an id").to_owned();
            lines.insert(id, line.to_owned());
        }
    }
    let map = rule_map();
    let wanted = IDS.iter().map(|id| (*id).to_owned()).chain(t3_ids);
    let (mut reached_count, mut missed) = (0, 0);
    for id in wanted {
        let Some(line) = lines.get(&id) else {
            println!("=== NOLINE {id}");
            continue;
        };
        let entry = entry(&json::parse(line).expect("parses")).expect("an entry");
        let Some((target, span)) = &entry.target else {
            continue;
        };
        let directory = if corpus::corpus_directory().join("next").join("cases").join(format!("{id}.wf")).is_file() {
            directory(true)
        } else {
            directory(false)
        };
        let result = check_under_draft(&directory, &id);
        let reached = match &result {
            Ok(()) => Verdict::Accept,
            Err(failure) => failure_verdict(failure),
        };
        if matched(target, *span, &reached, &map) {
            reached_count += 1;
            println!("=== REACHED {id}\n{line}\n");
        } else {
            missed += 1;
            println!("=== READY-MISS {id} want {target:?}\n{}\n", said(&result));
        }
    }
    println!("=== ready lines: {reached_count} reached, {missed} missed");
}
