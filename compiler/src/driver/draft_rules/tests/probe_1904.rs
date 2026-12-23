//! Temporary probes of #1904.
use super::*;

const PROGRAMS: [(&str, &str); 9] = [
    ("n_draft", include_str!("../../../../../tmp-1904/n_draft.wf")),
    ("n_control", include_str!("../../../../../tmp-1904/n_control.wf")),
    ("n_range", include_str!("../../../../../tmp-1904/n_range.wf")),
    ("n_range_control", include_str!("../../../../../tmp-1904/n_range_control.wf")),
    ("r_pure_index", include_str!("../../../../../tmp-1904/r_pure_index.wf")),
    ("r_pure_all", include_str!("../../../../../tmp-1904/r_pure_all.wf")),
    ("r_len_index", include_str!("../../../../../tmp-1904/r_len_index.wf")),
    ("r_len_all", include_str!("../../../../../tmp-1904/r_len_all.wf")),
    ("r_elem", include_str!("../../../../../tmp-1904/r_elem.wf")),
];

#[test]
fn probe_1904() {
    for (name, source) in PROGRAMS {
        for rules in [RuleSet::Active, RuleSet::Draft] {
            match judge(source, rules) {
                Ok(()) => println!("PROBE {name} {rules:?}: accepted"),
                Err(failure) => println!("PROBE {name} {rules:?}: {:?} {}", failure.rule_id(), failure.to_string().replace('\n', " ").chars().take(500).collect::<String>()),
            }
        }
    }
}
