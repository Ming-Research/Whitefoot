//! Temporary probes of #1904.
use super::*;

const PROGRAMS: [(&str, &str); 5] = [
    ("n_draft", include_str!("../../../../../tmp-1904/n_draft.wf")),
    ("n_control", include_str!("../../../../../tmp-1904/n_control.wf")),
    ("n_arm_draft", include_str!("../../../../../tmp-1904/n_arm_draft.wf")),
    ("n_arm_control", include_str!("../../../../../tmp-1904/n_arm_control.wf")),
    ("n_param", include_str!("../../../../../tmp-1904/n_param.wf")),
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
