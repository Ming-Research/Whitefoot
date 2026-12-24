//! Probes of item 1825, removed before the work ends.
use super::judge;
use crate::RuleSet;

fn turn(contract: &str, body: &str) -> String {
    format!("nocopy struct Sealed {{\n  value: u64;\n  invariant small(it): it.value <= 30_u64;\n}}\n\nfn turn(part: &Slots<Sealed, 4>, left: u64, right: u64) -> result: unit writes(part) contract {{\n  requires left < part^.len;\n  requires right < part^.len;\n{contract}}} {{\n{body}  return unit;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n")
}

#[test]
fn probe_1825_active_swap() {
    let swap = "swap(first: &part^[left], second: &part^[right]);\n";
    let mut out = String::new();
    let variants = [
        ("range", turn("  requires forall small(k in 0_u64..part^.len): part^[k].value <= 30_u64;\n", &format!("  {swap}"))),
        ("guards", turn("", &format!("  if part^[left].value <= 30_u64 {{\n    if part^[right].value <= 30_u64 {{\n      {swap}    }}\n  }}\n"))),
        ("writes", turn("", &format!("  set part^[right].value = 1_u64;\n  if part^[left].value <= 30_u64 {{\n    {swap}  }}\n"))),
    ];
    for (name, source) in &variants {
        for rules in [RuleSet::Active, RuleSet::Draft] {
            let verdict = match judge(source, rules) {
                Ok(()) => "accepted".to_owned(),
                Err(failure) => format!("{failure}"),
            };
            out.push_str(&format!("## {name} {rules:?}: {verdict}\n"));
        }
    }
    panic!("{out}");
}
