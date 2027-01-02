//! Corner cases of the one-slot-per-program build cache that a plain edit
//! sequence does not reach: fragment builds, a failed build, a damaged record,
//! a program read from another directory, and builds that publish at the same
//! time. The oracle of each case is the executable a cold build into an empty
//! cache produces, and the number of files each cache family holds.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use super::support::output_within;
use crate::support::run_command;

fn write_program(root: &Path, code: u8) {
    std::fs::create_dir_all(root).expect("create the program directory");
    std::fs::write(
        root.join("modules.wfg"),
        "pkg: [std::process];\n\nentry first = pkg::main;\n",
    )
    .expect("write the graph");
    std::fs::write(
        root.join("module.wfm"),
        "public fn main() -> status: std::process::ExitStatus pure doc \"Runs the entry.\";\n\npublic fn helper() -> status: std::process::ExitStatus pure doc \"Another function.\";\n",
    )
    .expect("write the interface");
    std::fs::write(
        root.join("main.wf"),
        format!(
            "fn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: {code}_u8);\n}}\n\nfn helper() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 77_u8);\n}}\n"
        ),
    )
    .expect("write the source");
}

/// [`write_program`] with an `atomic` statement in `main`, so the emitted module
/// carries a lock-ledger comment that names the program's source file.
fn write_locking_program(root: &Path, code: u8) {
    write_program(root, code);
    std::fs::write(
        root.join("module.wfm"),
        "public fn main() -> status: std::process::ExitStatus pure waits doc \"Runs the entry.\";\n\npublic fn helper() -> status: std::process::ExitStatus pure doc \"Another function.\";\n",
    )
    .expect("write the interface");
    std::fs::write(
        root.join("main.wf"),
        format!(
            "fn main() -> status: std::process::ExitStatus pure waits {{\n  let total = shared_new::<u64>(value: 0_u64);\n  atomic count = &total {{\n    set count^ = count^ +wrap 1_u64;\n  }}\n  return std::process::exit_status(code: {code}_u8);\n}}\n\nfn helper() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 77_u8);\n}}\n"
        ),
    )
    .expect("write the source");
}

/// Runs a build of the program's first entry; the result is the process
/// output so a caller may expect a failure.
fn run_build(root: &Path, cache: &Path, executable: &Path, extra: &[&str]) -> std::process::Output {
    let _ = std::fs::remove_file(executable);
    output_within(
        Command::new(crate::compiler_under_test())
            .arg("--graph")
            .arg(root.join("modules.wfg"))
            .arg("--entry")
            .arg("first")
            .arg("--cache")
            .arg(cache)
            .args(extra)
            .arg("--report")
            .arg("-o")
            .arg(executable),
        Duration::from_secs(600),
    )
    .expect("run the build")
}

/// A successful build's report line and executable bytes.
fn build(root: &Path, cache: &Path, executable: &Path, extra: &[&str]) -> (Vec<u8>, String) {
    let (bytes, report, _) = build_with_stdout(root, cache, executable, extra);
    (bytes, report)
}

/// [`build`] and the build's whole standard output, where the ledger options
/// print.
fn build_with_stdout(
    root: &Path,
    cache: &Path,
    executable: &Path,
    extra: &[&str],
) -> (Vec<u8>, String, String) {
    let built = run_build(root, cache, executable, extra);
    assert!(built.status.success(), "{built:?}");
    let stdout = String::from_utf8_lossy(&built.stdout).into_owned();
    let report = stdout
        .lines()
        .find(|line| line.starts_with("{\"build\":"))
        .unwrap_or_else(|| panic!("no report line: {stdout}"))
        .to_owned();
    (
        std::fs::read(executable).expect("read the executable"),
        report,
        stdout,
    )
}

/// The `--lock-ledger` lines of a build's standard output.
fn lock_lines(stdout: &str) -> Vec<&str> {
    stdout
        .lines()
        .filter(|line| line.starts_with("LOCK "))
        .collect()
}

fn exit_code(executable: &Path) -> Option<i32> {
    run_command(&mut Command::new(executable)).status.code()
}

/// The records of a cache family, publication files excluded.
fn records(cache: &Path, family: &str) -> Vec<PathBuf> {
    std::fs::read_dir(cache.join(family)).map_or_else(
        |_| Vec::new(),
        |entries| {
            entries
                .map(|entry| entry.expect("read the family").path())
                .filter(|path| {
                    !path
                        .file_name()
                        .is_some_and(|name| name.to_string_lossy().starts_with('.'))
                })
                .collect()
        },
    )
}

/// Publication files left in a family: a finished build leaves none.
fn leftovers(cache: &Path, family: &str) -> usize {
    std::fs::read_dir(cache.join(family)).map_or(0, |entries| {
        entries
            .filter(|entry| {
                entry
                    .as_ref()
                    .expect("read the family")
                    .file_name()
                    .to_string_lossy()
                    .starts_with('.')
            })
            .count()
    })
}

fn scratch(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!(
        "whitefoot-cache-slot-corners-{name}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).expect("create the scratch directory");
    root
}

#[test]
fn graph_check_without_entry_retains_module_verdicts() {
    let root = scratch("check-without-entry");
    let cache = root.join("cache");
    write_program(&root, 3);
    let check = |cache: Option<&Path>| {
        let mut command = Command::new(crate::compiler_under_test());
        command
            .arg("--check")
            .arg("--graph")
            .arg(root.join("modules.wfg"));
        if let Some(cache) = cache {
            command.arg("--cache").arg(cache);
        }
        let output = output_within(&mut command, Duration::from_secs(60)).expect("run graph check");
        assert!(output.status.success(), "{output:?}");
        (output.stdout, output.stderr)
    };
    let uncached = check(None);
    assert_eq!(check(Some(&cache)), uncached);
    let verdicts = records(&cache, "module-verdicts");
    assert!(
        !verdicts.is_empty(),
        "cold check did not retain module verdicts"
    );
    let marker = std::time::UNIX_EPOCH + Duration::from_secs(86_400);
    for path in &verdicts {
        std::fs::OpenOptions::new()
            .write(true)
            .open(path)
            .expect("open retained verdict")
            .set_times(std::fs::FileTimes::new().set_modified(marker))
            .expect("mark retained verdict");
    }
    assert_eq!(check(Some(&cache)), uncached);
    for path in &verdicts {
        assert_eq!(path.metadata().unwrap().modified().unwrap(), marker);
    }
    assert!(records(&cache, "composition-verdicts").is_empty());
    std::fs::remove_dir_all(&root).expect("remove graph check directory");
}

/// A check without an entry judges the function every named entry names
/// [MOD-9] and composes none of them: a pending declaration, which only
/// composition refuses [MOD-8], is accepted there.
#[test]
fn graph_check_without_entry_judges_entry_names_and_composes_none() {
    let root = scratch("module-only-invalid-entry");
    write_program(&root, 3);
    let graph = root.join("modules.wfg");
    let check = |arguments: &[&str]| {
        output_within(
            Command::new(crate::compiler_under_test())
                .arg("--graph")
                .arg(&graph)
                .arg("--check")
                .arg("--cache")
                .arg(root.join("cache"))
                .args(arguments),
            Duration::from_secs(60),
        )
        .expect("check the module program")
    };
    let rejected = |name: &str| {
        let entry = check(&["--entry", "first"]);
        assert!(!entry.status.success(), "{entry:?}");
        let verdict = String::from_utf8_lossy(&entry.stdout);
        assert!(
            verdict.contains("first: rejected:") && verdict.contains(name),
            "{entry:?}"
        );
    };
    let interface = root.join("module.wfm");
    let complete = std::fs::read_to_string(&interface).expect("read the interface");
    std::fs::write(
        &interface,
        format!("{complete}\npublic fn later() -> result: u8 pure doc \"Not written yet.\";\n"),
    )
    .expect("declare a function without a definition");
    let pending = check(&[]);
    assert!(pending.status.success(), "{pending:?}");
    rejected("later");

    std::fs::write(&interface, complete).expect("restore the interface");
    std::fs::write(
        &graph,
        "pkg: [std::process];\n\nentry first = pkg::missing;\n",
    )
    .expect("write a graph with an invalid entry selection");
    let missing = check(&[]);
    assert!(!missing.status.success(), "{missing:?}");
    let report = String::from_utf8_lossy(&missing.stderr);
    assert!(
        report.contains("modules.wfg:3:1: error[MOD-9]: EntryFunctionMissing"),
        "{missing:?}"
    );
    rejected("missing");
    std::fs::remove_dir_all(root).expect("remove entry check directory");
}

#[test]
fn same_named_bundles_in_one_cache_validate_the_object_contents() {
    let root = scratch("same-named-bundles");
    let cache = root.join("cache");
    let executable = root.join("program");
    let sources = [3, 7].map(|code| {
        let directory = root.join(code.to_string());
        std::fs::create_dir(&directory).expect("create source directory");
        let source = directory.join("entry.wf");
        std::fs::write(&source, format!(
            "fn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: {code}_u8);\n}}\n"
        )).expect("write entry with a distinct result");
        (source, code)
    });
    for (step, index) in [0, 1, 0, 1, 1].into_iter().enumerate() {
        let (source, code) = &sources[index];
        let output = output_within(
            Command::new(crate::compiler_under_test())
                .arg("--cache")
                .arg(&cache)
                .arg("--report")
                .arg(source)
                .arg("-o")
                .arg(&executable),
            Duration::from_secs(60),
        )
        .expect("build bundle");
        assert!(output.status.success(), "{output:?}");
        assert_eq!(exit_code(&executable), Some(*code));
        assert_eq!(records(&cache, "program-objects").len(), 1);
        let report = String::from_utf8(output.stdout).expect("build report");
        if step == 4 {
            assert!(report.contains("\"objects_compiled\":0,"), "{report}");
        } else if step != 0 {
            assert!(report.contains("\"objects_compiled\":1,"), "{report}");
        }
    }
    std::fs::remove_dir_all(&root).expect("remove bundle check directory");
}

#[cfg(target_os = "linux")]
fn relocated_cold_builds_match(options: &[&str]) {
    let root = scratch(
        options
            .last()
            .copied()
            .unwrap_or("plain")
            .trim_start_matches('-'),
    );
    let build = |checkout: &str, relative_output: bool| {
        let source_root = root.join(checkout);
        std::fs::create_dir(&source_root).expect("create source root");
        let source = source_root.join("deadlock_loop_join.wf");
        std::fs::write(
            &source,
            include_bytes!("../../../tests/programs/deadlock_loop_join.wf"),
        )
        .expect("write waiting program");
        let output_name = Path::new("waiting program");
        let output = source_root.join(output_name);
        let mut command = Command::new(crate::compiler_under_test());
        command
            .current_dir(&source_root)
            .args(options)
            .arg(&source)
            .arg("-o");
        command.arg(if relative_output {
            output_name
        } else {
            &output
        });
        let built = output_within(&mut command, Duration::from_secs(60)).expect("build program");
        assert!(built.status.success(), "{built:?}");
        std::fs::read(output).expect("read built program")
    };
    let first = build("one", true);
    let second = build("another checkout", false);
    let first_difference = first.iter().zip(&second).position(|(a, b)| a != b);
    assert!(
        first == second,
        "images differ at {first_difference:?}, lengths {} and {}",
        first.len(),
        second.len()
    );
    std::fs::remove_dir_all(root).expect("remove reproduced programs");
}

#[cfg(target_os = "linux")]
#[test]
fn plain_native_build_is_byte_identical_across_roots() {
    relocated_cold_builds_match(&[]);
}

#[cfg(target_os = "linux")]
#[test]
fn cached_native_build_is_byte_identical_across_roots() {
    relocated_cold_builds_match(&["--cache", "cache"]);
}

#[cfg(target_os = "linux")]
#[test]
fn full_lto_build_is_byte_identical_across_roots() {
    relocated_cold_builds_match(&["--full-lto"]);
}

#[cfg(target_os = "linux")]
#[test]
fn function_fragment_build_is_byte_identical_across_roots() {
    relocated_cold_builds_match(&["--cache", "cache", "--fragments", "function"]);
}

#[cfg(target_os = "linux")]
#[test]
fn moved_deadlock_reports_keep_distinct_same_named_inputs_and_reuse_objects() {
    let root = scratch("moved-deadlock");
    let cache = root.join("cache");
    let program = include_str!("../../../tests/programs/deadlock_loop_join.wf");
    let (producer, driver) = program.split_at(program.find("fn main()").unwrap());
    let producer = producer
        .strip_suffix('\n')
        .expect("blank line between functions");
    let mut first = None;
    for checkout in ["one", "another checkout"] {
        let checkout = root.join(checkout);
        let source_paths = ["producer/entry.wf", "driver/entry.wf"].map(|path| checkout.join(path));
        for (path, source) in source_paths.iter().zip([producer, driver]) {
            std::fs::create_dir_all(path.parent().unwrap()).expect("create source directory");
            std::fs::write(path, source).expect("write matching source basename");
        }
        let executable = checkout.join("program");
        let built = output_within(
            Command::new(crate::compiler_under_test())
                .args(["--fragments", "function", "--cache"])
                .arg(&cache)
                .args(["--report", "--lock-ledger", "-o"])
                .arg(&executable)
                .args(&source_paths),
            Duration::from_secs(60),
        )
        .expect("build the deadlocking program");
        assert!(built.status.success(), "{built:?}");
        let report = String::from_utf8(built.stdout).expect("build report and lock ledger");
        assert!(
            lock_lines(&report)
                .iter()
                .any(|line| line.contains(source_paths[0].to_str().unwrap()))
        );
        let image = std::fs::read(&executable).expect("read linked image");
        if let Some(previous) = &first {
            assert!(report.contains("\"objects_compiled\":0,"), "{report}");
            assert!(previous == &image, "relocation changed the linked image");
        } else {
            assert!(!report.contains("\"objects_compiled\":0,"), "{report}");
            first = Some(image);
        }
        let output = run_command(Command::new(executable).env("WF_DRIVERS", "1"));
        assert!(!output.status.success(), "{output:?}");
        super::contexts::assert_report_waits(
            &String::from_utf8(output.stderr).expect("deadlock report"),
            &[
                (
                    None,
                    "waits for the guard of the atomic statement at entry.wf [input 1]:3:5",
                ),
                (
                    Some(0),
                    "waits at entry.wf [input 2]:7:3 to join the context spawned at entry.wf [input 2]:6:5 (implicit join at the end of this loop iteration)",
                ),
            ],
        );
    }
    std::fs::remove_dir_all(root).expect("remove moved deadlock fixture");
}

/// Builds [`write_program`] from the directory that holds it, once under an
/// absolute `TMPDIR` and once under the relative name of the same directory,
/// which POSIX resolves from the process's working directory.
#[cfg(unix)]
fn build_under_temporary_directories(name: &str, extra: &[&str]) {
    for relative in [false, true] {
        let root = scratch(&format!("{name}-{relative}"));
        write_program(&root, 7);
        std::fs::create_dir_all(root.join("tmp")).expect("create the temporary directory");
        let temporary = if relative {
            PathBuf::from("tmp")
        } else {
            root.join("tmp")
        };
        let mut command = Command::new(crate::compiler_under_test());
        command
            .current_dir(&root)
            .env("TMPDIR", &temporary)
            .args(["--graph", "modules.wfg", "--entry", "first", "-o", "out"])
            .args(extra);
        let built = output_within(&mut command, Duration::from_secs(600)).expect("run the build");
        assert!(built.status.success(), "TMPDIR {temporary:?}: {built:?}");
        assert_eq!(exit_code(&root.join("out")), Some(7));
        std::fs::remove_dir_all(root).expect("remove the temporary directory check");
    }
}

#[cfg(unix)]
#[test]
fn a_build_accepts_a_relative_temporary_directory() {
    build_under_temporary_directories("relative-tmpdir", &[]);
}

#[cfg(unix)]
#[test]
fn a_cached_build_accepts_a_relative_temporary_directory() {
    build_under_temporary_directories("relative-tmpdir-cached", &["--cache", "cache"]);
}

/// LLVM, and so clang, takes its temporary directory from the first set of
/// `TMPDIR`, `TMP`, `TEMP` and `TEMPDIR`
/// (`llvm/lib/Support/Unix/Path.inc`, `getEnvTempDir`); a relative name in the
/// last of them resolves from the caller's working directory like the others.
#[cfg(unix)]
#[test]
fn a_build_accepts_a_relative_tempdir_variable() {
    for relative in [false, true] {
        let root = scratch(&format!("relative-tempdir-variable-{relative}"));
        write_program(&root, 7);
        std::fs::create_dir_all(root.join("tmp")).expect("create the temporary directory");
        let temporary = if relative {
            PathBuf::from("tmp")
        } else {
            root.join("tmp")
        };
        let mut command = Command::new(crate::compiler_under_test());
        command
            .current_dir(&root)
            .env_remove("TMPDIR")
            .env_remove("TMP")
            .env_remove("TEMP")
            .env("TEMPDIR", &temporary)
            .args(["--graph", "modules.wfg", "--entry", "first", "-o", "out"]);
        let built = output_within(&mut command, Duration::from_secs(600)).expect("run the build");
        assert!(built.status.success(), "TEMPDIR {temporary:?}: {built:?}");
        assert_eq!(exit_code(&root.join("out")), Some(7));
        std::fs::remove_dir_all(root).expect("remove the temporary directory check");
    }
}

/// The `"fragments":N` of a build report.
fn fragment_count(report: &str) -> usize {
    let tail = report
        .split("\"fragments\":")
        .nth(1)
        .unwrap_or_else(|| panic!("no fragments in {report}"));
    tail.split(',')
        .next()
        .and_then(|number| number.parse().ok())
        .unwrap_or_else(|| panic!("no fragment count in {report}"))
}

/// A `--fragments` build keeps one object for each fragment, not one for each
/// edit, and the cache of the whole-program build beside it stays reusable:
/// the options are part of the slot, so alternating them thrashes nothing.
#[test]
fn fragment_builds_keep_one_object_per_fragment_across_edits() {
    let root = scratch("fragments");
    let program = root.join("program");
    let cache = root.join("cache");
    let executable = root.join("out");
    write_program(&program, 1);
    let (_, whole) = build(&program, &cache, &executable, &[]);
    assert_eq!(fragment_count(&whole), 1);
    assert_eq!(records(&cache, "program-objects").len(), 1);

    let mut fragments = None;
    for code in [1_u8, 2, 3, 4, 1] {
        write_program(&program, code);
        let (_, report) = build(&program, &cache, &executable, &["--fragments", "function"]);
        assert_eq!(exit_code(&executable), Some(i32::from(code)));
        let count = fragment_count(&report);
        assert!(count >= 2, "a function split of two functions: {report}");
        // The whole-program object keeps its own slot beside the fragments'.
        let expected = *fragments.get_or_insert(count) + 1;
        assert_eq!(
            records(&cache, "program-objects").len(),
            expected,
            "after code {code}: {report}"
        );
        assert_eq!(leftovers(&cache, "program-objects"), 0);
    }
    // An edit of one function leaves the others' objects in use.
    write_program(&program, 5);
    let (_, report) = build(&program, &cache, &executable, &["--fragments", "function"]);
    assert!(!report.contains("\"objects_reused\":0,"), "{report}");
    // The whole-program build is still reusable after all those edits of the
    // fragment build, once its own source is current.
    write_program(&program, 1);
    build(&program, &cache, &executable, &[]);
    assert_eq!(exit_code(&executable), Some(1));
    let (_, report) = build(&program, &cache, &executable, &[]);
    assert!(report.contains("\"module_reused\":true"), "{report}");
    assert!(report.contains("\"objects_compiled\":0,"), "{report}");
    let _ = std::fs::remove_dir_all(&root);
}

/// A failed build, a damaged record and a program read from another directory
/// each leave the slot usable: no build reads a wrong record, and the next
/// build of the original sources gives the cold build's executable. The
/// program carries a lock-ledger comment, which names its source file, so the
/// program read from another directory also shows that the comment is no part
/// of what the compiler's object is keyed by.
#[test]
fn a_slot_survives_a_failed_build_a_damaged_record_and_a_moved_program() {
    let root = scratch("survives");
    let program = root.join("program");
    let cache = root.join("cache");
    let executable = root.join("out");
    write_locking_program(&program, 3);
    let (cold, _, cold_stdout) =
        build_with_stdout(&program, &cache, &executable, &["--lock-ledger"]);
    let cold_lock = lock_lines(&cold_stdout);
    assert!(
        !cold_lock.is_empty(),
        "the program has a lock ledger: {cold_stdout}"
    );
    assert_eq!(exit_code(&executable), Some(3));

    // A source the compiler rejects publishes nothing and replaces nothing.
    std::fs::write(
        program.join("main.wf"),
        "fn main() -> status: std::process::ExitStatus pure {\n  return 5_u8;\n}\n\nfn helper() -> status: std::process::ExitStatus pure {\n  return std::process::exit_status(code: 77_u8);\n}\n",
    )
    .expect("write the rejected source");
    let rejected = run_build(&program, &cache, &executable, &[]);
    assert!(!rejected.status.success(), "{rejected:?}");
    write_locking_program(&program, 3);
    let (_, report) = build(&program, &cache, &executable, &[]);
    assert!(report.contains("\"module_reused\":true"), "{report}");
    assert!(report.contains("\"objects_compiled\":0,"), "{report}");

    // Damaged slot files are misses; the build replaces them in place.
    for family in ["entry-modules", "program-objects"] {
        let record = records(&cache, family).pop().expect("one record");
        let mut bytes = std::fs::read(&record).expect("read the record");
        let middle = bytes.len() / 2;
        bytes[middle] ^= 0xff;
        std::fs::write(&record, &bytes).expect("damage the record");
    }
    let (rebuilt, report) = build(&program, &cache, &executable, &[]);
    assert!(report.contains("\"module_reused\":false"), "{report}");
    assert!(!report.contains("\"objects_compiled\":0,"), "{report}");
    assert!(rebuilt == cold, "a damaged record changed the executable");
    for family in ["entry-modules", "program-objects"] {
        let record = records(&cache, family).pop().expect("one record");
        let length = std::fs::metadata(&record).expect("stat").len();
        let file = std::fs::OpenOptions::new()
            .write(true)
            .open(&record)
            .expect("open the record");
        file.set_len(length / 3).expect("truncate the record");
    }
    let (rebuilt, _) = build(&program, &cache, &executable, &[]);
    assert!(rebuilt == cold, "a truncated record changed the executable");
    let (_, report) = build(&program, &cache, &executable, &[]);
    assert!(report.contains("\"module_reused\":true"), "{report}");
    assert!(report.contains("\"objects_compiled\":0,"), "{report}");

    // The same program read from another directory is the same program.
    let moved = root.join("elsewhere").join("moved");
    write_locking_program(&moved, 3);
    let (_, report, moved_stdout) =
        build_with_stdout(&moved, &cache, &executable, &["--lock-ledger"]);
    assert_eq!(exit_code(&executable), Some(3));
    assert!(report.contains("\"module_reused\":true"), "{report}");
    // The ledger names the moved file, and the object is still the cached one.
    let moved_lock = lock_lines(&moved_stdout);
    assert_eq!(moved_lock.len(), cold_lock.len(), "{moved_stdout}");
    assert!(
        moved_lock.iter().all(|line| line.contains("elsewhere")),
        "{moved_stdout}"
    );
    assert!(
        cold_lock.iter().all(|line| !line.contains("elsewhere")),
        "{cold_stdout}"
    );
    assert!(report.contains("\"objects_compiled\":0,"), "{report}");
    assert_eq!(records(&cache, "entry-modules").len(), 1);
    assert_eq!(records(&cache, "program-objects").len(), 1);
    // `--emit-llvm` writes the complete module, ledger comments included,
    // from the same cache.
    let module = root.join("moved.ll");
    let emitted = output_within(
        Command::new(crate::compiler_under_test())
            .arg("--graph")
            .arg(moved.join("modules.wfg"))
            .arg("--entry")
            .arg("first")
            .arg("--cache")
            .arg(&cache)
            .arg("--emit-llvm")
            .arg("-o")
            .arg(&module),
        Duration::from_secs(600),
    )
    .expect("emit the module");
    assert!(emitted.status.success(), "{emitted:?}");
    let text = std::fs::read_to_string(&module).expect("read the emitted module");
    let comments: Vec<&str> = text
        .lines()
        .filter(|line| line.starts_with("; lock: "))
        .collect();
    assert_eq!(comments.len(), moved_lock.len(), "{text}");
    assert!(
        comments.iter().all(|line| line.contains("elsewhere")),
        "{comments:?}"
    );
    let _ = std::fs::remove_dir_all(&root);
}

/// Builds of one program from different sources that publish into one cache
/// at the same time each give their own executable, and leave one record and
/// no publication file in each family.
#[test]
fn concurrent_builds_of_one_program_leave_one_record_each_and_the_right_executables() {
    let root = scratch("concurrent");
    let cache = root.join("cache");
    let sides: Vec<(PathBuf, PathBuf, u8)> = [(10_u8, "left"), (20, "right")]
        .into_iter()
        .map(|(code, name)| {
            let program = root.join(name);
            write_program(&program, code);
            (program, root.join(format!("{name}-out")), code)
        })
        .collect();
    // The first build fills the runtime units, so the rounds below race on
    // the slot alone.
    build(&sides[0].0, &cache, &sides[0].1, &[]);
    for round in 0..4 {
        std::thread::scope(|scope| {
            let handles: Vec<_> = sides
                .iter()
                .map(|(program, executable, code)| {
                    let cache = &cache;
                    scope.spawn(move || {
                        let built = run_build(program, cache, executable, &[]);
                        assert!(built.status.success(), "round {round}: {built:?}");
                        assert_eq!(exit_code(executable), Some(i32::from(*code)));
                    })
                })
                .collect();
            for handle in handles {
                handle.join().expect("a build panicked");
            }
        });
        for family in ["entry-modules", "program-objects"] {
            assert_eq!(records(&cache, family).len(), 1, "round {round}: {family}");
            assert_eq!(leftovers(&cache, family), 0, "round {round}: {family}");
        }
    }
    let _ = std::fs::remove_dir_all(&root);
}
