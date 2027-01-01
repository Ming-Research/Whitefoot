//! Temporary (W2267): the compiler's verdicts on the testing round's programs.

use super::{CompilerLimits, check};
use crate::SourceInput;

#[test]
fn formal_probe_verdicts() {
    let directory = concat!(env!("CARGO_MANIFEST_DIR"), "/../proof/Fixtures/FormalProbe");
    let mut paths: Vec<_> = std::fs::read_dir(directory)
        .expect("the programs")
        .map(|entry| entry.expect("an entry").path())
        .collect();
    paths.sort();
    let mut lines = String::new();
    for path in paths {
        let name = path.file_name().expect("a name").to_string_lossy().into_owned();
        let text = std::fs::read(&path).expect("a program");
        let verdict = check(&[SourceInput::new("main.wf", &text)], CompilerLimits::default());
        let shown = match verdict {
            Ok(()) => "accepted".to_owned(),
            Err(failure) => failure.to_string().replace('\n', " ").chars().take(260).collect(),
        };
        lines.push_str(&format!("VERDICT {name}: {shown}\n"));
    }
    panic!("{lines}");
}
