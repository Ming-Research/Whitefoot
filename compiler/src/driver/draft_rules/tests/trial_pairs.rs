//! TRIAL: each conformance program with a decided condition, and the program
//! with every such condition's value passed through a function first.

use super::{judge, span};
use crate::RuleSet;

const HELPER: &str = "fn seen_at_run(value: Bool) -> result: Bool pure {\n  doc \"Returns the value and promises nothing of it.\";\n  return value;\n}\n\n";

fn wrapped(source: &str, from: usize, to: usize, index: usize) -> Option<String> {
    let line = source[..from].rfind('\n').map_or(0, |at| at + 1);
    let text = &source[line..from];
    let start = text.trim_start();
    if !(start.starts_with("if ") || start.starts_with("let ")) {
        return None;
    }
    let pad = &text[..text.len() - start.len()];
    let condition = &source[from..to];
    let bare = condition.bytes().all(|byte| byte.is_ascii_alphanumeric() || byte == b'_');
    let (named, operand) = if bare {
        (String::new(), condition.to_owned())
    } else {
        (format!("{pad}let tested_{index} = {condition};\n"), format!("tested_{index}"))
    };
    Some(format!(
        "{}{named}{pad}let outcome_{index} = seen_at_run(value: {operand});\n{text}outcome_{index}{}",
        &source[..line],
        &source[to..]
    ))
}

fn verdict(source: &str) -> (String, Option<(usize, usize)>) {
    match judge(source, RuleSet::Draft) {
        Ok(()) => ("accept".to_owned(), None),
        Err(failure) => {
            let decided = failure.kind_name() == Some("RedundantCondition");
            let at = decided.then(|| span(&failure)).map(|range| (range.start, range.end));
            (format!("{} {}", failure.rule_id().unwrap_or("none"), failure.kind_name().unwrap_or("none")), at)
        }
    }
}

#[test]
#[ignore = "a walk of its own job"]
fn trial_pairs() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/conformance");
    let mut paths = Vec::new();
    for directory in ["cases", "next/cases"] {
        for entry in std::fs::read_dir(root.join(directory)).expect("the cases") {
            let path = entry.expect("an entry").path();
            if path.extension().is_some_and(|extension| extension == "wf") {
                paths.push(path);
            }
        }
    }
    paths.sort();
    let threads = std::thread::available_parallelism().map_or(4, std::num::NonZero::get);
    let current_of: Vec<std::sync::Mutex<(String, std::time::Instant)>> =
        (0..threads).map(|_| std::sync::Mutex::new((String::new(), std::time::Instant::now()))).collect();
    let left = std::sync::atomic::AtomicUsize::new(threads);
    std::thread::scope(|scope| {
        let (current_of, left) = (&current_of, &left);
        scope.spawn(move || {
            while left.load(std::sync::atomic::Ordering::Relaxed) > 0 {
                std::thread::sleep(std::time::Duration::from_secs(5));
                for slot in current_of {
                    let held = slot.lock().expect("a slot");
                    if held.1.elapsed().as_secs() > 240 {
                        println!("STUCK {}", held.0);
                        std::process::exit(3);
                    }
                }
            }
        });
        for worker in 0..threads {
            let paths = &paths;
            std::thread::Builder::new()
                .stack_size(64 << 20)
                .spawn_scoped(scope, move || {
                    for path in paths.iter().skip(worker).step_by(threads) {
                        let Ok(source) = std::fs::read_to_string(path) else { continue };
                        let name = path.file_stem().expect("a name").to_string_lossy();
                        let mark = |step: usize, text: &str| {
                            *current_of[worker].lock().expect("a slot") =
                                (format!("{name} step {step}\n{text}"), std::time::Instant::now());
                        };
                        mark(0, &source);
                        let (_, mut at) = verdict(&source);
                        if at.is_none() {
                            continue;
                        }
                        let first = source.find("fn ").expect("a function");
                        let head = if first == 0 { 0 } else { source.find("\nfn ").map_or(first, |found| found + 1) };
                        let mut current = format!("{}{HELPER}{}", &source[..head], &source[head..]);
                        let mut steps = Vec::new();
                        let mut last = String::new();
                        for index in 1..80 {
                            mark(index, &current);
                            let (found, next) = verdict(&current);
                            last = found;
                            at = next;
                            let Some((from, to)) = at else { break };
                            let Some(changed) = wrapped(&current, from, to, index) else {
                                last = format!("NOT WRAPPED at {:?}", &current[from..to]);
                                break;
                            };
                            steps.push(format!("{from}-{to}"));
                            current = changed;
                        }
                        println!("PAIR {name} head {head} steps {} then {last}", steps.join(","));
                    }
                    *current_of[worker].lock().expect("a slot") =
                        ("none".to_owned(), std::time::Instant::now() + std::time::Duration::from_secs(86400));
                    left.fetch_sub(1, std::sync::atomic::Ordering::Relaxed);
                })
                .expect("a thread");
        }
    });
}
