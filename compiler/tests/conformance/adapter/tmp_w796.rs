//! Temporary, for #796: what the draft's rules give each ledger entry that
//! misses its target, in full, and every manifest case of the ENT, MSR,
//! CALL, GIVE, OP and SET families against its target in the overlay (the
//! ledger's target, else the manifest's), to sort the differences by cause.
//! Run by the temporary workflow `tmp-w796.yml`; both are deleted before the
//! full check.

use super::*;

fn directory(new_case: bool) -> PathBuf {
    if new_case {
        corpus::corpus_directory().join("next").join("cases")
    } else {
        corpus::corpus_directory().join("cases")
    }
}

/// The failure's lines a reader needs to name the missing fact: each but the
/// marker and the repair, cut at 220 characters.
fn brief(result: &Result<(), CompilationFailure>) -> String {
    match result {
        Ok(()) => "accepted".to_owned(),
        Err(failure) => failure
            .to_string()
            .lines()
            .filter(|line| {
                let line = line.trim_start();
                !line.starts_with("marker:") && !line.starts_with("mechanical_fix:")
            })
            .map(|line| line.chars().take(220).collect::<String>())
            .collect::<Vec<_>>()
            .join("\n"),
    }
}

/// The ledger entries the new checker missed at 3ea7278db.
const MISSES: &[&str] = &[
    "call3-pos-a-fill-through-an-exclusive-view-keeps-both-lengths",
    "call4-pos-result-field-measure-reaches-the-caller",
    "ent2-pos-borrowed-page-length-after-append",
    "ent4-pos-origin-affine-child",
    "ent4-pos-origin-boolean",
    "ent4-pos-origin-nested",
    "ent5-pos-enum-copy-value-delivery",
    "ent5-pos-enum-move-value-delivery",
    "ent6-pos-field-image-call-result",
    "fn8-pos-disjunctive-guard-through-exact-alias",
    "fn8-pos-opaque-guard-survives-holder-rebinding",
    "fn9-neg-result-empty-forward",
    "fn9-pos-result-conditional-joins",
    "fn9-pos-result-value-transport",
    "fn9-pos-routed-ok-struct-payload-match",
    "fn9-pos-routed-ok-struct-payload-propagate",
    "msr3-pos-entry-written-reference-ensures",
    "msr4-pos-narrow-shift-quotient-product-bound",
    "msr4-pos-shift-quotient-product-bound",
    "msr5-pos-measures-through-owned-transfers",
    "msr5-pos-two-measure-clause",
    "op1-pos-infix-rows-run",
    "op1-pos-integer-width-sign-run",
    "op10-pos-insert-remove-append-split",
    "op14-neg-free-empty-nonempty-window",
    "op16-pos-requires-struct",
    "op17-pos-power-of-two-shift",
    "op6-pos-checked-integer-evidence",
    "op6-pos-exact-domain-proofs",
    "op6-pos-generic-conversions",
    "op6-pos-nearest-rounding",
    "op8-pos-integer-width-edges-run",
    "own6-pos-a-helper-re-lends-its-view-destination",
    "prov6-neg-an-empty-run-release-needs-a-proof",
    "ref2-neg-page-reference-after-user-without-length-ensures",
    "ref2-neg-slot-reference-after-result-list-without-length-relation",
    "ref2-neg-slot-reference-after-user-without-length-ensures",
    "ref2-pos-box-held-page-reference-after-user-length-ensures",
    "ref2-pos-page-reference-after-user-length-ensures",
    "ref2-pos-page-reference-element-after-user-length-ensures",
    "ref2-pos-page-reference-symbolic-index-after-user-length-ensures",
    "ref2-pos-range-reference-after-user-length-ensures",
    "ref2-pos-ring-slot-reference-after-user-length-ensures",
    "ref2-pos-run-element-page-reference-after-user-length-ensures",
    "ref2-pos-slot-reference-after-result-length-ensures",
    "ref2-pos-slot-reference-after-result-list-length-ensures",
    "ref2-pos-slot-reference-after-user-length-ensures",
    "share-pos-map-callee-key-and-set-one-object",
    "syscreate-run-below-subdirectory",
    "syscreate-run-existing-directory",
    "syscreate-run-existing-file-kept",
    "syscreate-run-links",
    "syscreate-run-names",
    "syscreate-run-new-file",
    "syshostpath-run-absolute-from-file",
    "syshostpath-run-data-directory",
    "syshostpath-run-linked-components",
    "syshostpath-run-missing-directory",
    "sysreplace-run-open-handles",
    "sysreplace-run-remove-twice",
    "sysreplace-run-rename-missing",
    "sysreplace-run-rename-replaces",
    "sysreplace-run-sync-directory",
    "systcp-connection-two-halves",
    "sysubdir-run-create",
    "sysubdir-run-dot-names",
    "sysubdir-run-existing",
    "sysubdir-run-file-error",
    "sysubdir-run-move-into-directory",
    "sysubdir-run-move-missing",
    "sysubdir-run-move-open-handles",
    "sysubdir-run-move-replaces",
    "sysubdir-run-namespace",
    "type11-neg-enum-payload-argument",
    "type11-neg-received-value-keeps-debt",
    "type11-pos-call-result-sealed-at-receiver",
    "type11-pos-enum-payload-field-argument",
    "type11-pos-enum-payload-interface-member",
    "type11-pos-enum-payload-option-argument",
    "type11-pos-payload-binder-sealed",
    "x-arith-iadd-wrap-overflow-to-negative",
    "x-arith-isub-wrap-min-roundtrip-runs",
    "x-arith-wrapping-overflow-observed",
    "x-child-reborrow-run",
];

#[test]
fn tmp_w796_misses_said() {
    let entries = ledger()
        .into_iter()
        .map(|entry| (entry.id.clone(), entry))
        .collect::<BTreeMap<_, _>>();
    let map = rule_map();
    let mut said = Vec::new();
    for id in MISSES {
        let Some(entry) = entries.get(*id) else {
            said.push(format!("## {id}: no ledger entry"));
            continue;
        };
        let Some((target, span)) = &entry.target else {
            continue;
        };
        let result = check_under_draft(&directory(entry.new_case), id);
        let reached = match &result {
            Ok(()) => Verdict::Accept,
            Err(failure) => failure_verdict(failure),
        };
        if matched(target, *span, &reached, &map) {
            said.push(format!("## {id}: reached"));
        } else {
            said.push(format!("## {id} want {target:?}\n{}", brief(&result)));
        }
    }
    panic!("{}", said.join("\n"));
}

#[test]
fn tmp_w796_each_ledger_miss_in_full() {
    let entries = ledger();
    let map = rule_map();
    let mut missed = 0;
    let mut lines = Vec::new();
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
        lines.push(format!("## {} want {target:?}\n{}", entry.id, brief(&result)));
    }
    panic!("{missed} ledger entries miss their target\n{}", lines.join("\n"));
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
    let mut differ = Vec::new();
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
            differ.push(format!(
                "## {family} {id} want {target:?} ({})\n{}",
                if from_ledger { "ledger" } else { "manifest" },
                brief(&result)
            ));
        }
    }
    let counts = counts
        .iter()
        .map(|(family, (cases, differences))| format!("{family}: {cases} cases, {differences} differ"))
        .collect::<Vec<_>>();
    panic!("{}\n{}", counts.join("; "), differ.join("\n"));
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
        // T1, section 4, the rows of C3 and of C5's renumbered cases.
        "ent3-neg-s4-scaled-requirement-chain",
        "ent5-neg-offset-derived-only",
        "ent5-neg-offset-delivery-derived-only",
        "ent2-neg-requirement-names-append-slot-element",
        "ent2-neg-requirement-readonly-field-unbounded-subscript",
        "ent2-neg-requirement-measure-unbounded-subscript",
        "ent2-neg-definition-expanded-before-bound",
        "ent2-neg-requirement-place-offset-through-definition-unbounded",
        "ent5-neg-grow-then-element-write-invariant",
        "ent5-neg-grow-nested-old-capacity-range",
        "ent5-neg-grow-capacity-dependent-range",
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
    let mut report = Vec::new();
    for id in wanted {
        let Some(line) = lines.get(&id) else {
            report.push(format!("## {id}: no ready line"));
            continue;
        };
        let entry = entry(&json::parse(line).expect("parses")).expect("an entry");
        let Some((target, span)) = &entry.target else {
            continue;
        };
        let is_source = |new_case: bool| {
            let at = directory(new_case);
            at.join(format!("{id}.wf")).is_file() || at.join(&id).is_dir()
        };
        let directory = if is_source(true) {
            directory(true)
        } else if is_source(false) {
            directory(false)
        } else {
            report.push(format!("## {id}: no source"));
            continue;
        };
        let result = check_under_draft(&directory, &id);
        let reached = match &result {
            Ok(()) => Verdict::Accept,
            Err(failure) => failure_verdict(failure),
        };
        if matched(target, *span, &reached, &map) {
            reached_count += 1;
            report.push(format!("## {id}: reached"));
        } else {
            missed += 1;
            report.push(format!("## {id} want {target:?}\n{}", brief(&result)));
        }
    }
    panic!("ready lines: {reached_count} reached, {missed} missed\n{}", report.join("\n"));
}
