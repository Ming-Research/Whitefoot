//! Temporary probes of #1844; removed before the work is handed in.
use super::{BoundedOutput, OverlapLowering, SourceInput, build_linked_executable, test_directory};
use std::process::Command;

fn results(bundle: &str, step: usize, sanitize: bool, long: bool) -> Vec<String> {
    let mut lines = Vec::new();
    for (index, program) in bundle.split("=== ").skip(1).enumerate() {
        let (name, source) = program.split_once('\n').expect("a name");
        let mut line = name.to_owned();
        for overlap in [OverlapLowering::Off, OverlapLowering::On] {
            let compiled = crate::compile_with_overlap(
                &[SourceInput::new("t.wf", source.as_bytes())],
                crate::CompilerLimits::default(),
                overlap,
            );
            let module = match compiled {
                Ok(module) => module,
                Err(failure) => {
                    let text = format!("{failure}").replace('\n', " | ");
                    line.push_str(&format!(" STOP {}", &text[..text.len().min(if long { 420 } else { 160 })]));
                    break;
                }
            };
            if index % step != 0 {
                line.push_str(" ok");
                continue;
            }
            let arguments: &[&str] = if sanitize { &["-fsanitize=address"] } else { &[] };
            let text = if sanitize {
                module.sanitized(crate::Sanitizer::Address).into_string()
            } else {
                module.into_string()
            };
            let directory = test_directory();
            let executable = build_linked_executable(&text, None, arguments, &directory);
            let output = Command::new(executable).env("WF_WORKERS", "4").bounded_output().expect("run");
            let error = String::from_utf8_lossy(&output.stderr);
            let report = error.lines().find(|line| line.contains("Sanitizer")).unwrap_or("");
            line.push_str(&format!(" {:?}{report}", output.status.code()));
            let _ = std::fs::remove_dir_all(directory);
        }
        lines.push(line);
    }
    lines
}

#[test]
fn hand_a() {
    let lines = results(include_str!("probe_1844/hand.txt"), 1, false, true);
    panic!("{}", lines.join("\n"));
}

#[test]
fn hand_sanitized() {
    let lines = results(include_str!("probe_1844/hand.txt"), 1, true, false);
    panic!("{}", lines.iter().filter(|line| !line.contains("STOP")).cloned().collect::<Vec<_>>().join("\n"));
}

fn random(bundle: &str) {
    let lines = results(bundle, 5, false, false);
    let count = lines.len();
    let bad = lines
        .into_iter()
        .filter(|line| line.contains("STOP") || line.split("Some(").skip(1).any(|rest| !rest.starts_with("0)")) || line.contains("None"))
        .collect::<Vec<_>>();
    assert!(bad.is_empty(), "{} of {count}\n{}", bad.len(), bad.join("\n"));
}

macro_rules! randoms { ($($name:ident $file:literal)*) => { $(#[test] fn $name() { random(include_str!($file)); })* } }
randoms! { r0 "probe_1844/r0.txt" r1 "probe_1844/r1.txt" r2 "probe_1844/r2.txt" r3 "probe_1844/r3.txt" r4 "probe_1844/r4.txt" r5 "probe_1844/r5.txt" r6 "probe_1844/r6.txt" r7 "probe_1844/r7.txt" }
