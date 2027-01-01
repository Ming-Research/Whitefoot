//! Temporary: prints the compiler's verdict on each function of two programs of the Lean fixture.
#[test]
fn prints_the_verdicts() {
    let lean = include_str!("../../../proof/Fixtures/ForwardedPrograms.lean");
    let directory = crate::programs::support::fixture_directory();
    let mut report = String::new();
    for name in ["routes", "astray"] {
        let head = format!("private def {name} := \"");
        let rest = &lean[lean.find(&head).expect("a program") + head.len()..];
        let text = &rest[..rest.find('"').expect("its end")];
        let parts: Vec<&str> = text.trim_end().split("\n\n").collect();
        let last = parts.len() - 1;
        let mut texts = vec![("all".to_owned(), text.to_owned())];
        for part in &parts[4..last] {
            let title = part.lines().next().expect("a line").chars().take(20).collect();
            texts.push((title, format!("{}\n\n{part}\n\n{}\n", parts[..4].join("\n\n"), parts[last])));
        }
        for (title, text) in texts {
            directory.write_nested("p.wf", text.as_bytes());
            let output = crate::support::run_command(
                std::process::Command::new(crate::compiler_under_test())
                    .current_dir(directory.path())
                    .args(["--check", "p.wf"]),
            );
            let said = String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr);
            let said = said.replace('\n', " | ").chars().take(260).collect::<String>();
            report += &format!("== {name} {title}: {:?} {said}\n", output.status.code());
        }
    }
    panic!("{report}");
}
