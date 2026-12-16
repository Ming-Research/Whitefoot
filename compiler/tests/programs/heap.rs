use super::support::{compile_and_run, compile_program};

#[test]
fn owned_link_cursors_walk_edit_and_reset_lists_and_trees() {
    let llvm = compile_program("owned_link_cursors.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn growable_vector_grows_by_affine_replace_and_runs_its_checks() {
    let llvm = compile_program("growable_vec.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success());
    // Length and free slots after reserving 24, capacity after the fill, then
    // length and free slots after reserving 8 [MSR-1].
    assert_eq!(output.stdout, [0, 24, 24, 0, 8]);
    assert!(output.stderr.is_empty());
}

#[test]
fn musttail_consumes_a_deep_heap_linked_sequence() {
    let llvm = compile_program("tail_list.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[cfg(target_os = "linux")]
#[test]
fn atomic_block_can_enter_an_endless_loop() {
    use std::io::ErrorKind;
    use std::process::Command;
    use std::time::Duration;

    let program = super::support::build_program(&compile_program("termination-probe/atomic-loop.wf"));

    let control =
        super::support::run_command(Command::new(program.executable()).env("WF_DRIVERS", "1"));
    assert_eq!(control.status.code(), Some(0), "{control:?}");
    let observed = super::support::output_within(
        Command::new(program.executable()).env("WF_DRIVERS", "1").arg("spin"),
        Duration::from_millis(200),
    );
    assert_eq!(
        observed.expect_err("child still running at deadline").kind(),
        ErrorKind::TimedOut
    );
}

#[cfg(target_os = "linux")]
#[test]
fn recursion_can_enter_a_freshly_written_child() {
    use std::process::Command;
    use std::time::Duration;

    let program = super::support::build_program(&compile_program("termination-probe/fresh-child.wf"));

    let mut command = Command::new("prlimit");
    command.args(["--as=1342177280", "--core=0", "--"]);
    command.arg(program.executable()).env("WF_DRIVERS", "1");
    let control = super::support::run_command(&mut command);
    assert_eq!(control.status.code(), Some(0), "{control:?}");
    let observed = super::support::output_within(command.arg("grow"), Duration::from_secs(2))
        .expect("the capped child must report exhaustion within the observation window");
    assert!(!observed.status.success(), "{observed:?}");
    assert_eq!(observed.stderr, b"{\"resource\":\"heap\"}\n", "{observed:?}");
}

#[cfg(target_os = "linux")]
#[test]
fn termination_research_finite_programs() {
    for name in [
        "termination-probe/finite.wf",
        "recursive_tree.wf",
        "tail_list.wf",
        "termination-probe/window.wf",
    ] {
        let output = compile_and_run(&compile_program(name));
        assert_eq!(output.status.code(), Some(0), "{name}: {output:?}");
    }
}

#[cfg(target_os = "linux")]
#[test]
fn termination_research_marked_controls() {
    use std::io::ErrorKind;
    use std::process::Command;
    use std::time::Duration;

    let service = super::support::build_program(&compile_program("termination-probe/service.wf"));
    let finite = service.run_with_settings(None, &[("WF_DRIVERS", "1")]);
    assert_eq!(finite.status.code(), Some(0), "{finite:?}");
    let waiting = service.run_with_settings_and_arguments(
        None,
        &[("WF_DRIVERS", "1")],
        &[b"serve"],
    );
    assert!(!waiting.status.success(), "{waiting:?}");
    let report = String::from_utf8_lossy(&waiting.stderr);
    assert!(report.contains("waits for the guard"), "{report}");
    assert!(report.contains("join contexts"), "{report}");

    let program =
        super::support::build_program(&compile_program("termination-probe/unmeasured.wf"));
    let control = program.run_with_workers(None);
    assert_eq!(control.status.code(), Some(0), "{control:?}");
    for count in 1..=4 {
        let mode = std::iter::repeat_n("x", count);
        let output = super::support::output_within(
            Command::new(program.executable())
                .env("WF_DRIVERS", "1")
                .args(mode),
            Duration::from_millis(200),
        );
        assert_eq!(
            output.expect_err("child still running at deadline").kind(),
            ErrorKind::TimedOut,
            "{count} extra arguments"
        );
    }
}

#[cfg(target_os = "linux")]
#[test]
fn termination_research_concrete_callback_cycles() {
    use std::path::Path;
    use std::process::Command;

    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/programs");
    let names = [
        "termination-probe/callback",
        "termination-probe/callback-recursive",
    ];
    let local = names.map(|name| {
        let output = super::support::run_command(
            Command::new(crate::compiler_under_test())
                .arg("--graph")
                .arg(corpus.join(name).join("modules.wfg"))
                .args(["--check-module", "pkg::library"]),
        );
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        (output.stdout, output.stderr)
    });
    assert_eq!(local[0], local[1], "the library's local verdict must agree");
    for name in names {
        let llvm = super::support::compile_corpus_module_program(name, "callback");
        let output = compile_and_run(&llvm);
        assert_eq!(output.status.code(), Some(0), "{name}: {output:?}");
    }
}

#[test]
fn a_mutually_recursive_walk_sharing_its_borrows_matches_its_loop() {
    let llvm = compile_program("shared_environment.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}

#[test]
fn byte_string_builds_searches_and_publishes_its_report() {
    let llvm = compile_program("byte_string.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert_eq!(output.stdout, b"length=43 brown=10 cat=none\n");
    assert!(output.stderr.is_empty());
}

#[test]
fn a_borrowed_match_binder_passed_on_after_a_read_or_a_write_passes_its_field() {
    let llvm = compile_program("borrowed_binders.wf");
    let output = compile_and_run(&llvm);
    assert!(output.status.success(), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
}
