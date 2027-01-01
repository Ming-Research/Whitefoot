//! Temporary: prints the compiler's verdict on two programs of the Lean fixture.
#[test]
fn prints_the_verdicts() {
    let lean = include_str!("../../../proof/Fixtures/ForwardedPrograms.lean");
    let directory = crate::programs::support::fixture_directory();
    let mut report = String::new();
    let text = |name: &str| {
        let head = format!("private def {name} := \"");
        let rest = &lean[lean.find(&head).expect("a program") + head.len()..];
        rest[..rest.find('"').expect("its end")].to_owned()
    };
    let wide = |text: String| {
        text.replace("reads(s.slots.len)", "reads(s)").replace("reads(s.count)", "reads(s)")
            .replace("reads(w[j].len)", "reads(w)").replace("reads(v[j].len)", "reads(v)")
    };
    let parts = text("parts");
    for (title, text) in [
        ("rereads", text("rereads")),
        ("rereads wide", wide(text("rereads"))),
        ("parts", parts.clone()),
        ("parts wide", wide(parts.clone())),
        ("member weakened", parts.replace("requires imin(s^.slots.len, 3_u64) < 2_u64;", "requires s^.slots.len >= 0_u64;")),
        ("element weakened", parts.replace("requires imin(v^[j].len, 3_u64) < 2_u64;", "requires v^[j].len >= 0_u64;")),
    ] {
        directory.write_nested("p.wf", text.as_bytes());
        let output = crate::support::run_command(
            std::process::Command::new(crate::compiler_under_test())
                .current_dir(directory.path())
                .args(["--check", "p.wf"]),
        );
        let said = String::from_utf8_lossy(&output.stdout).into_owned() + &String::from_utf8_lossy(&output.stderr);
        let said = said.replace('\n', " | ").chars().take(300).collect::<String>();
        report += &format!("== {title}: {:?} {said}\n", output.status.code());
    }
    panic!("{report}");
}
