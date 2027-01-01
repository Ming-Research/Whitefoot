//! A build cache keeps one whole-program output and one object for each
//! program, so its size does not grow with the number of edits built into it.
//! Each case builds a small module program with `--cache`, as a developer's
//! repeated builds of one program do, and reads the cache directory and the
//! build's own report.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use super::support::output_within;
use crate::support::run_command;

/// A program with two entries, `first` and `second`, each exiting with the
/// code its function names.
fn write_program(root: &Path, first: u8, second: u8) {
    std::fs::create_dir_all(root).expect("create the program directory");
    std::fs::write(
        root.join("modules.wfg"),
        "pkg: [std::process];\n\nentry first = pkg::main;\n\nentry second = pkg::second;\n",
    )
    .expect("write the graph");
    std::fs::write(
        root.join("module.wfm"),
        "public fn main() -> status: std::process::ExitStatus pure doc \"Runs the first entry.\";\n\npublic fn second() -> status: std::process::ExitStatus pure doc \"Runs the second entry.\";\n",
    )
    .expect("write the interface");
    std::fs::write(
        root.join("main.wf"),
        format!(
            "fn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: {first}_u8);\n}}\n\nfn second() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: {second}_u8);\n}}\n"
        ),
    )
    .expect("write the source");
}

/// A one-entry program whose interface function and function body each hold a
/// `doc` string that reads `words`, and whose entry exits with `code`.
fn write_documented_program(root: &Path, words: &str, code: u8) {
    std::fs::create_dir_all(root).expect("create the program directory");
    std::fs::write(
        root.join("modules.wfg"),
        "pkg: [std::process];\n\nentry first = pkg::main;\n",
    )
    .expect("write the graph");
    std::fs::write(
        root.join("module.wfm"),
        format!(
            "public fn main() -> status: std::process::ExitStatus pure doc \"Runs the entry, {words}.\";\n"
        ),
    )
    .expect("write the interface");
    std::fs::write(
        root.join("main.wf"),
        format!(
            "fn main() -> status: std::process::ExitStatus pure {{\n  doc \"Returns the status, {words}.\";\n  return std::process::exit_status(code: {code}_u8);\n}}\n"
        ),
    )
    .expect("write the source");
}

/// Runs the build of `entry` of the program in `root` into `cache`.
fn run_build(root: &Path, entry: &str, cache: &Path, executable: &Path) -> std::process::Output {
    let _ = std::fs::remove_file(executable);
    output_within(
        Command::new(crate::compiler_under_test())
            .arg("--graph")
            .arg(root.join("modules.wfg"))
            .arg("--entry")
            .arg(entry)
            .arg("--cache")
            .arg(cache)
            .arg("--report")
            .arg("-o")
            .arg(executable),
        Duration::from_secs(600),
    )
    .expect("run the build")
}

/// Builds `entry` of the program in `root` into `cache` and returns the
/// executable's bytes and the build's report line.
fn build(root: &Path, entry: &str, cache: &Path, executable: &Path) -> (Vec<u8>, String) {
    let built = run_build(root, entry, cache, executable);
    assert!(built.status.success(), "{built:?}");
    let stdout = String::from_utf8_lossy(&built.stdout);
    let report = stdout
        .lines()
        .find(|line| line.starts_with("{\"build\":"))
        .unwrap_or_else(|| panic!("no report line: {stdout}"))
        .to_owned();
    (
        std::fs::read(executable).expect("read the executable"),
        report,
    )
}

fn exit_code(executable: &Path) -> Option<i32> {
    run_command(&mut Command::new(executable)).status.code()
}

/// How many records a cache family holds, publication files excluded.
fn records(cache: &Path, family: &str) -> usize {
    std::fs::read_dir(cache.join(family)).map_or(0, |entries| {
        entries
            .map(|entry| entry.expect("read the family").file_name())
            .filter(|name| !name.to_string_lossy().starts_with('.'))
            .count()
    })
}

fn scratch(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!(
        "whitefoot-cache-slots-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).expect("create the scratch directory");
    root
}

/// Every edit of one entry replaces the output and object the build before it
/// left, so the cache holds one of each however many edits are built; going
/// back to an earlier source rebuilds the same executable; a second entry
/// takes a slot of its own; and an unchanged rebuild reuses all of it.
#[test]
fn edits_of_one_program_replace_its_output_and_object_in_the_cache() {
    let root = scratch("edits");
    let program = root.join("program");
    let cache = root.join("cache");
    let executable = root.join("first");
    let mut original = None;
    for code in [1_u8, 2, 3, 4, 1] {
        write_program(&program, code, 9);
        let (bytes, _) = build(&program, "first", &cache, &executable);
        assert_eq!(exit_code(&executable), Some(i32::from(code)));
        assert_eq!(records(&cache, "entry-modules"), 1, "after code {code}");
        assert_eq!(records(&cache, "program-objects"), 1, "after code {code}");
        // The last source is the first again, built over the other edits'
        // records: the executable is the one the cold build produced.
        match &original {
            None => original = Some(bytes),
            Some(first) if code == 1 => {
                assert!(
                    &bytes == first,
                    "the executable differs from the cold build's"
                );
            }
            Some(_) => {}
        }
    }
    let (_, rebuilt) = build(&program, "first", &cache, &executable);
    assert!(rebuilt.contains("\"module_reused\":true"), "{rebuilt}");
    assert!(rebuilt.contains("\"objects_compiled\":0,"), "{rebuilt}");
    assert!(!rebuilt.contains("\"objects_reused\":0,"), "{rebuilt}");
    // Nothing was compiled, so no module text was staged for a compile.
    assert!(rebuilt.contains("\"fragment_text_bytes\":0,"), "{rebuilt}");
    let second = root.join("second");
    build(&program, "second", &cache, &second);
    assert_eq!(exit_code(&second), Some(9));
    assert_eq!(records(&cache, "entry-modules"), 2);
    assert_eq!(records(&cache, "program-objects"), 2);
    let (_, rebuilt) = build(&program, "first", &cache, &executable);
    assert!(rebuilt.contains("\"module_reused\":true"), "{rebuilt}");
    assert!(rebuilt.contains("\"objects_compiled\":0,"), "{rebuilt}");
    let (_, rebuilt) = build(&program, "second", &cache, &second);
    assert!(rebuilt.contains("\"module_reused\":true"), "{rebuilt}");
    assert!(rebuilt.contains("\"objects_compiled\":0,"), "{rebuilt}");
    let _ = std::fs::remove_dir_all(&root);
}

/// Rewording the `doc` strings of a built program leaves every step of its
/// build as the build before did it: the rebuild takes the emitted module from
/// the cache, compiles no native object, stages no fragment text and records
/// no function analysis, and the executable is the same bytes. An edit of code
/// redoes all of that, and a `doc` string that is not well formed [FORM-7] is
/// rejected though the cache holds the build before it, with that build's
/// record left in place. The in-process cases in `driver/tests/doc_edits.rs`
/// reach the module and the analyses; only a build through the command reaches
/// the native objects, which is the gap this case fills with one cold build
/// and one build of an edit of code.
#[test]
fn a_reworded_doc_redoes_no_step_of_the_build() {
    let root = scratch("doc-edit");
    let program = root.join("program");
    let cache = root.join("cache");
    let executable = root.join("first");
    write_documented_program(&program, "first wording", 4);
    let (cold_bytes, cold) = build(&program, "first", &cache, &executable);
    assert_eq!(exit_code(&executable), Some(4));
    assert!(cold.contains("\"module_reused\":false"), "{cold}");
    assert!(!cold.contains("\"objects_compiled\":0,"), "{cold}");
    assert!(!cold.contains("\"analyses_recorded\":0,"), "{cold}");

    // Both `doc` strings are worded differently, and the second is longer.
    let reworded = "a second wording, longer than the first and reading \\\"otherwise\\\"";
    write_documented_program(&program, reworded, 4);
    for round in 0..2 {
        let (bytes, rebuilt) = build(&program, "first", &cache, &executable);
        assert!(
            rebuilt.contains("\"module_reused\":true"),
            "round {round}: {rebuilt}"
        );
        assert!(
            rebuilt.contains("\"objects_compiled\":0,"),
            "round {round}: {rebuilt}"
        );
        assert!(
            !rebuilt.contains("\"objects_reused\":0,"),
            "round {round}: {rebuilt}"
        );
        assert!(
            rebuilt.contains("\"fragment_text_bytes\":0,"),
            "round {round}: {rebuilt}"
        );
        assert!(
            rebuilt.contains("\"analyses_recorded\":0,"),
            "round {round}: {rebuilt}"
        );
        assert!(bytes == cold_bytes, "round {round}: the executable changed");
        assert_eq!(records(&cache, "entry-modules"), 1, "round {round}");
        assert_eq!(records(&cache, "program-objects"), 1, "round {round}");
    }

    // An edit of code is a different program.
    write_documented_program(&program, reworded, 5);
    let (_, edited) = build(&program, "first", &cache, &executable);
    assert_eq!(exit_code(&executable), Some(5));
    assert!(edited.contains("\"module_reused\":false"), "{edited}");
    assert!(!edited.contains("\"objects_compiled\":0,"), "{edited}");
    assert!(!edited.contains("\"analyses_recorded\":0,"), "{edited}");

    // A `doc` string in a spelling FORM-7 refuses is rejected, twice, and
    // leaves no executable.
    write_documented_program(&program, "spelled \\u{41}", 5);
    for round in 0..2 {
        let rejected = run_build(&program, "first", &cache, &executable);
        assert!(!rejected.status.success(), "round {round}: {rejected:?}");
        let said = format!(
            "{}{}",
            String::from_utf8_lossy(&rejected.stdout),
            String::from_utf8_lossy(&rejected.stderr)
        );
        assert!(said.contains("FORM-7"), "round {round}: {said}");
        assert!(!executable.exists(), "round {round}");
    }
    // The record of the last good build stands: its own bytes are reused.
    write_documented_program(&program, reworded, 5);
    let (_, rebuilt) = build(&program, "first", &cache, &executable);
    assert!(rebuilt.contains("\"module_reused\":true"), "{rebuilt}");
    assert!(rebuilt.contains("\"objects_compiled\":0,"), "{rebuilt}");
    let _ = std::fs::remove_dir_all(&root);
}

/// Two different programs that name the same entry share a slot when they
/// share a cache directory, and each build replaces the other's record. Each
/// executable is still the one its own source produces: the same bytes as when
/// it was built over the other program's record.
#[test]
fn programs_sharing_an_entry_name_and_a_cache_each_build_their_own_executable() {
    let root = scratch("shared");
    let cache = root.join("cache");
    let one = root.join("one");
    let two = root.join("two");
    write_program(&one, 11, 0);
    write_program(&two, 22, 0);
    let executable = root.join("program");
    let mut first_builds: [Option<Vec<u8>>; 2] = [None, None];
    for round in 0..3 {
        for (index, (program, code)) in [(&one, 11), (&two, 22)].into_iter().enumerate() {
            let (bytes, report) = build(program, "first", &cache, &executable);
            assert_eq!(exit_code(&executable), Some(code), "round {round}");
            assert!(report.contains("\"module_reused\":false"), "{report}");
            assert_eq!(records(&cache, "entry-modules"), 1);
            assert_eq!(records(&cache, "program-objects"), 1);
            match &first_builds[index] {
                None => first_builds[index] = Some(bytes),
                Some(first) => assert!(
                    &bytes == first,
                    "round {round}: program {index} differs from its first build"
                ),
            }
        }
    }
    let _ = std::fs::remove_dir_all(&root);
}

/// A source bundle named on the command line keeps one object in the cache
/// however many edits are built, as a module program does: the program
/// identity of a bundle is its relative file names and options, not its text
/// or its place on the host.
#[test]
fn edits_of_a_source_bundle_replace_its_object_in_the_cache() {
    let root = scratch("bundle");
    let cache = root.join("cache");
    let executable = root.join("program");
    let mut original = None;
    let build_bundle = |code: u8| {
        std::fs::write(
            root.join("program.wf"),
            format!(
                "fn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: {code}_u8);\n}}\n"
            ),
        )
        .expect("write the source");
        let _ = std::fs::remove_file(&executable);
        // A relative name, so the logical path is the one typed.
        let built = output_within(
            Command::new(crate::compiler_under_test())
                .current_dir(&root)
                .arg("program.wf")
                .arg("--cache")
                .arg("cache")
                .arg("--report")
                .arg("-o")
                .arg("program"),
            Duration::from_secs(600),
        )
        .expect("run the build");
        assert!(built.status.success(), "{built:?}");
        let stdout = String::from_utf8_lossy(&built.stdout).into_owned();
        assert_eq!(exit_code(&executable), Some(i32::from(code)));
        (
            std::fs::read(&executable).expect("read the executable"),
            stdout,
        )
    };
    for code in [1_u8, 2, 3, 4, 1] {
        let (bytes, _) = build_bundle(code);
        assert_eq!(records(&cache, "program-objects"), 1, "after code {code}");
        match &original {
            None => original = Some(bytes),
            Some(first) if code == 1 => {
                assert!(
                    &bytes == first,
                    "the executable differs from the cold build's"
                );
            }
            Some(_) => {}
        }
    }
    let (_, rebuilt) = build_bundle(1);
    assert!(rebuilt.contains("\"objects_compiled\":0,"), "{rebuilt}");
    assert!(!rebuilt.contains("\"objects_reused\":0,"), "{rebuilt}");
    let _ = std::fs::remove_dir_all(&root);
}
