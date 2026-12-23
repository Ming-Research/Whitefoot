//! Temporary probes of #1904.
use super::*;

const PROGRAMS: [(&str, &str); 4] = [
    ("e_all", include_str!("../../../../../tmp-1904/e_all.wf")),
    ("e_all_call", include_str!("../../../../../tmp-1904/e_all_call.wf")),
    ("e_index_first", include_str!("../../../../../tmp-1904/e_index_first.wf")),
    ("e_box_field", include_str!("../../../../../tmp-1904/e_box_field.wf")),
];

#[test]
fn probe_1904() {
    for (name, source) in PROGRAMS {
        let (outcome, groups) = judged(source);
        println!("PROBE ==== {name}: active {}", &outcome[..outcome.len().min(900)]);
        for group in groups.iter().filter(|group| group.old.is_some()) {
            for record in group.functions.iter().filter(|record| record.function == "main") {
                match &record.permissions {
                    Ok(permissions) => {
                        for line in lines(permissions, |node| record.spell(node)) {
                            println!("PROBE    new {line}");
                        }
                    }
                    Err(failure) => println!("PROBE    fails {failure:?}"),
                }
            }
        }
    }
}
