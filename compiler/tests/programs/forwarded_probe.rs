//! Temporary: prints the compiler's verdict on each program of the Lean fixture.
#[test]
fn prints_the_verdicts() {
    let lean = include_str!("../../../proof/Fixtures/ForwardedPrograms.lean");
    let text = |name: &str| {
        let head = format!("private def {name} := \"");
        let rest = &lean[lean.find(&head).expect("a program") + head.len()..];
        rest[..rest.find('"').expect("its end")].to_owned()
    };
    let directory = crate::programs::support::fixture_directory();
    let mut report = String::new();
    let mut run = |name: &str, text: &str| {
        directory.write_nested("p.wf", text.as_bytes());
        let output = crate::support::run_command(
            std::process::Command::new(crate::compiler_under_test())
                .current_dir(directory.path())
                .args(["--check", "p.wf"]),
        );
        let said = String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr);
        let said = said.replace('\n', " | ").chars().take(260).collect::<String>();
        report += &format!("== {name}: {:?} {said}\n", output.status.code());
    };
    let weak = "requires p^.len >= 0_u64;";
    let domains = text("domains");
    let mut changes: Vec<(&str, String, String)> = domains
        .lines()
        .map(str::trim)
        .filter(|l| l.starts_with("requires") && l.contains("p^"))
        .map(|l| ("domains", l.to_owned(), weak.to_owned()))
        .collect();
    for (name, old, new) in [
        ("windows", "requires s^.len <= d^.cap - d^.len;", "requires s^.len <= d^.cap;"),
        ("windows", "requires s^.len - i <= d^.cap - d^.len;", "requires s^.len - i <= d^.cap;"),
        ("windows", "requires p^.len > 0_u64;", weak),
        ("windows", "requires p^.len >= 2_u64;", "requires p^.len >= 1_u64;"),
        ("windows", "requires p^.len >= 1_u64;", weak),
        ("windows", "ensures p^.len + 2_u64 == entry(p)^.len;", "ensures p^.len + 1_u64 == entry(p)^.len;"),
        ("references", "requires p^.len > 0_u64;", weak),
        ("references", "requires q^.len > 0_u64;", "requires q^.len >= 0_u64;"),
        ("references", "requires p^.len > 1_u64;", "requires p^.len > 0_u64;"),
        ("references", "requires s^.slots.len >= 1_u64;", "requires s^.slots.len >= 0_u64;"),
        ("references", "requires 1_u64 <= t^.slots.len;", "requires 0_u64 <= t^.slots.len;"),
        ("references", "requires p^[i].len >= 1_u64;", "requires p^[i].len >= 0_u64;"),
        ("again", "requires imin(p^.len, 3_u64) < 2_u64;", weak),
        ("quotient", "x <= 7_u64", "x <= 8_u64"),
    ] {
        changes.push((name, old.to_owned(), new.to_owned()));
    }
    let quotient = text("quotient");
    let alone = quotient
        .replace("bor(n <= 3_u64, w^.len == 0_u64)", "n <= 3_u64")
        .replace("bor(x <= 7_u64, p^.len == 0_u64)", "x <= 7_u64");
    run("quotient alone", &alone);
    let slice = quotient.replace("Slots<u64, 4>", "[u64]");
    run("slice", &slice);
    run("slice, one more", &slice.replace("x <= 7_u64", "x <= 8_u64"));
    run("slice, no window", &slice.replace("bor(n <= 3_u64, w^.len == 0_u64)", "n <= 3_u64")
        .replace("bor(x <= 7_u64, p^.len == 0_u64)", "bor(x <= 7_u64, x == 6_u64);\n  requires p^.len >= 0_u64"));
    for name in ["domains", "windows", "references", "quotient", "step", "again"] {
        run(name, &text(name));
    }
    for (name, old, new) in changes {
        // `copied` is the first function with this requirement.
        run(&format!("{name}: {old}"), &text(name).replacen(&old, &new, 1));
    }
    let step = text("step");
    let split = step
        .replace("requires p^.len > 1_u64;", "requires bor(p^.len > 1_u64, p^.len == 1_u64);")
        .replace("use (r^.len > 1_u64);", "use (r^.len >= 1_u64);");
    run("step direct", &step.replace("r^", "p^"));
    run("split", &split);
    run("split direct", &split.replace("r^", "p^"));
    panic!("{report}");
}
