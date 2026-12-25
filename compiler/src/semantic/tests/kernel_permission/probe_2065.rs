//! Temporary probe of #2065: a ring element's formation beside a front placement.
use super::*;

#[test]
fn probe_2065() {
    let (outcome, groups) = judged(include_str!("../../../../../tmp-2065/e_orders.wf"));
    println!("PROBE active {}", &outcome[..outcome.len().min(900)]);
    for group in groups.iter().filter(|group| group.old.is_some()) {
        for record in &group.functions {
            match &record.permissions {
                Ok(permissions) => {
                    for line in lines(permissions, |node| record.spell(node)) {
                        println!("PROBE {} {line}", record.function);
                    }
                }
                Err(failure) => println!("PROBE {} fails {}", record.function, failure.0),
            }
        }
    }
}
