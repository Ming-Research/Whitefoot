//! TRIAL (#1972): every single-file case with a separation certificate, and
//! the probe of the downstream gaps, under both rule sets.

use std::path::{Path, PathBuf};

use super::judge;
use crate::RuleSet;

const COLLIDING: &str = "fn scatter(row: &[u64], g: &[u64]) -> result: unit reads(row), writes(g) contract {
  requires forall rows(k in 0_u64..row^.len): row^[k] < g^.len;
} {
  let count = row^.len;
  for (
    k in 0_u64..count,
    apart(i, j) {
    }
  ) {
    let r = row^[k];
    set g^[r] = k;
  }
  return unit;
}

fn main() -> status: std::process::ExitStatus pure {
  return std::process::exit_status(code: 0_u8);
}
";

#[test]
#[ignore = "trial"]
fn every_certificate_case_under_both_rule_sets() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut cases: Vec<PathBuf> = vec![root.join("research/investigations/downstream-gaps/probes/08-scatter-slices.wf")];
    for directory in ["tests/conformance/cases", "tests/conformance/next/cases", "tests/programs"] {
        for entry in std::fs::read_dir(root.join(directory)).expect("the directory is read") {
            cases.push(entry.expect("the entry is read").path());
        }
    }
    cases.sort();
    let mut texts = vec![("colliding".to_owned(), COLLIDING.to_owned())];
    for case in cases {
        if let Ok(text) = std::fs::read_to_string(&case)
            && text.contains("apart(")
        {
            texts.push((case.file_name().expect("a file").to_string_lossy().into_owned(), text));
        }
    }
    for (name, text) in &texts {
        eprintln!("TRIAL case {name}");
        let shown = |rules| match judge(text, rules) {
            Ok(()) => "accepted".to_owned(),
            Err(failure) => failure.to_string().replace('\n', " | ").chars().take(300).collect::<String>(),
        };
        let (active, draft) = (shown(RuleSet::Active), shown(RuleSet::Draft));
        eprintln!("TRIAL verdict {name}\n  active {active}\n  draft  {draft}");
    }
}
