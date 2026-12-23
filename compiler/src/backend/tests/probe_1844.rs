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
                    line.push_str(&format!(" STOP {}", text.chars().take(if long { 420 } else { 260 }).collect::<String>()));
                    break;
                }
            };
            if index % step != 0 {
                line.push_str(" ok");
                continue;
            }
            let text = if sanitize {
                module.sanitized(crate::Sanitizer::Address).into_string()
            } else {
                module.into_string()
            };
            let directory = test_directory();
            let executable = build_linked_executable(&text, None, &[], &directory);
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
fn texts() {
    let mut out = String::new();
    for (overlap, functions) in [(OverlapLowering::Off, &["tail", "branch", "carried", "nested"][..]), (OverlapLowering::On, &["guarded", "nested"][..])] {
        let module = crate::compile_with_overlap(&[SourceInput::new("t.wf", include_bytes!("probe_1844/routes.wf"))], crate::CompilerLimits::default(), overlap)
            .unwrap_or_else(|failure| panic!("{failure}")).into_string();
        for function in functions {
            out.push_str(super::emitted_function(&module, function));
            out.push('\n');
        }
        for line in module.lines().filter(|line| line.starts_with("define ")) {
            out.push_str(&line.chars().take(150).collect::<String>());
            out.push('\n');
        }
    }
    panic!("{out}");
}

/// Every clang of the child process adds the sanitizer.
#[test]
fn hand_sanitized() {
    let output = Command::new(std::env::current_exe().expect("this test program"))
        .args(["--include-ignored", "--exact", "backend::tests::probe_1844::child", "--nocapture"])
        .env("CCC_OVERRIDE_OPTIONS", "# +-fsanitize=address")
        .bounded_output()
        .expect("run the child");
    let text = format!("{}\n{}", String::from_utf8_lossy(&output.stdout), String::from_utf8_lossy(&output.stderr));
    let kept = text.lines()
        .filter(|line| line.starts_with("h_") || line.contains("rror") || line.contains("anitizer") || line.contains("cannot") || line.contains("panicked"))
        .take(150)
        .map(|line| format!("> {}", line.chars().take(260).collect::<String>())).collect::<Vec<_>>();
    panic!("{}", kept.join("\n"));
}

#[test]
#[ignore = "run by hand_sanitized"]
fn child() {
    if std::env::var_os("CCC_OVERRIDE_OPTIONS").is_none() {
        return;
    }
    let bundle = include_str!("probe_1844/hand.txt");
    std::thread::scope(|scope| {
        for program in bundle.split("=== ").skip(1) {
            scope.spawn(move || {
                let name = program.lines().next().unwrap_or("");
                let line = std::panic::catch_unwind(|| results(&format!("=== {program}"), 1, true, false).join(""))
                    .unwrap_or_else(|_| format!("{name} PANIC"));
                if !line.contains("STOP") {
                    println!("{line}");
                }
            });
        }
    });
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
