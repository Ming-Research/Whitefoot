//! Temporary probes of #1904.
use super::*;

const PROGRAMS: [(&str, &str); 4] = [
    ("e_swap_all", include_str!("../../../../../tmp-1904/e_swap_all.wf")),
    ("e_swap_box", include_str!("../../../../../tmp-1904/e_swap_box.wf")),
    ("e_direct_all", include_str!("../../../../../tmp-1904/e_direct_all.wf")),
    ("e_direct_box", include_str!("../../../../../tmp-1904/e_direct_box.wf")),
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
