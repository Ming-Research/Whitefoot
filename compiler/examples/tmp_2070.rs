//! Temporary probe of #2070: each program of `tmp-2070/programs.txt` under the
//! active and the draft rules. A line `=== name` starts a program, and the
//! ordinary `main` follows one that has none.
use whitefoot::{CompilerLimits, RuleSet, SourceInput, check_under};

const HEAD: &str = "\nfn main() -> status: std::process::ExitStatus pure {\n";
const END: &str = "  return std::process::exit_status(code: 0_u8);\n}\n";

fn main() {
    let text = std::fs::read_to_string("tmp-2070/programs.txt").expect("programs");
    for part in text.split("=== ").skip(1) {
        let (name, rest) = part.split_once('\n').expect("a name");
        let (items, body) = rest.split_once("--- main\n").unwrap_or((rest, ""));
        let source = format!("{}\n{HEAD}{body}{END}", items.trim_end());
        for (rules, set) in [("active", RuleSet::Active), ("draft", RuleSet::Draft)] {
            let input = [SourceInput::new("probe.wf", source.as_bytes())];
            let verdict = match check_under(&input, CompilerLimits::default(), set) {
                Ok(()) => "ACCEPTED".to_owned(),
                Err(failure) => {
                    let said = failure.to_string().replace('\n', " | ");
                    format!("{:?} {}", failure.rule_id(), said.chars().take(420).collect::<String>())
                }
            };
            println!("PROBE {name} {rules}: {verdict}");
        }
    }
}
