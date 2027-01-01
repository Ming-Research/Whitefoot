use std::path::{Path, PathBuf};
use std::process::Command;

use super::support::{
    CompiledProgram, build_program, compile_program, first_difference, fixture_directory,
    run_command,
};

/// The oracle's families. Each must be generated and answered whole.
const FAMILIES: [&str; 11] = [
    "arithmetic",
    "corners",
    "integers",
    "reads",
    "redis",
    "rounding",
    "special",
    "text_corners",
    "timeouts",
    "windows",
    "writes",
];

/// The directory of this module's programs and its oracle.
fn extended_float_directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("compiler package must live directly under the repository root")
        .join("tests")
        .join("programs")
        .join("extended_float")
}

/// Runs the oracle with the arguments, which must succeed and print nothing.
fn run_oracle(arguments: &[&std::ffi::OsStr]) {
    let output = run_command(
        Command::new("python3")
            .arg("-I")
            .arg("-B")
            .arg(extended_float_directory().join("reference.py"))
            .args(arguments),
    );
    assert!(
        output.status.success() && output.stdout.is_empty() && output.stderr.is_empty(),
        "{output:?}"
    );
}

/// One family's requests, whose count is that of the expected replies.
fn requests_and_replies(directory: &Path, family: &str) -> (String, String) {
    let read = |suffix: &str| {
        std::fs::read_to_string(directory.join(family).with_extension(suffix))
            .unwrap_or_else(|error| panic!("{family}.{suffix}: {error}"))
    };
    let (asked, expected) = (read("in"), read("out"));
    assert!(!asked.is_empty(), "{family}: no requests");
    assert_eq!(
        asked.lines().count(),
        expected.lines().count(),
        "{family}: the oracle omitted a reply"
    );
    (asked, expected)
}

/// Rounding, special values and texts known without the oracle's arithmetic
/// protect it: hand-derived fields and what a C program printed on x86-64
/// Linux.
#[test]
fn the_extended_oracle_matches_known_landmarks() {
    run_oracle(&["selfcheck".as_ref()]);
}

/// Conversion, arithmetic, ceiling, reading and writing through the public
/// interfaces against the exact-rational oracle. `driver.wf` answers each
/// request line, and its replies are compared line by line.
#[test]
fn extended_numbers_agree_with_the_exact_rational_oracle() {
    let directory = fixture_directory();
    let program = std::thread::scope(|scope| {
        let generated =
            scope.spawn(|| run_oracle(&["generate".as_ref(), directory.path().as_ref()]));
        let program = build_program(&compile_program("extended_float/driver.wf"));
        generated.join().expect("the oracle's thread");
        program
    });
    let mut names: Vec<_> = std::fs::read_dir(directory.path())
        .expect("read the generated families")
        .map(|entry| entry.expect("a generated file").path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "in"))
        .map(|path| path.file_stem().expect("a family name").to_owned())
        .collect();
    names.sort();
    assert_eq!(names, FAMILIES, "the oracle's required families changed");
    std::thread::scope(|scope| {
        for family in FAMILIES {
            let (program, directory) = (&program, directory.path());
            scope.spawn(move || compare_family(program, directory, family));
        }
    });
}

/// TEMPORARY: the part of the library test whose families are new or extended.
#[test]
fn the_added_families_agree_with_the_exact_rational_oracle() {
    let directory = fixture_directory();
    let families = ["corners", "redis", "rounding", "text_corners", "windows"];
    let mut arguments = vec!["generate".as_ref(), directory.path().as_os_str()];
    arguments.extend(families.map(std::ffi::OsStr::new));
    run_oracle(&arguments);
    let program = build_program(&compile_program("extended_float/driver.wf"));
    for family in families {
        compare_family(&program, directory.path(), family);
    }
}

/// Answers one family's requests with the driver and compares every reply.
fn compare_family(program: &CompiledProgram, directory: &Path, family: &str) {
    let (asked, expected) = requests_and_replies(directory, family);
    let output = program.run_with_piped_input(asked.as_bytes(), true);
    assert!(
        output.status.success() && output.stderr.is_empty(),
        "{family}: {:?}: {}",
        output.status,
        String::from_utf8_lossy(&output.stderr)
    );
    let actual = String::from_utf8(output.stdout).expect("the replies are text");
    if let Some(difference) = first_difference(&asked, &expected, &actual) {
        panic!("{family}: {difference}");
    }
}

/// The oracle's replies against C's `long double` on the processor that
/// defines the format, with glibc's reading and writing. With the test above
/// this makes the library's results those of x87 bit for bit; a NaN is one
/// reply whatever its sign and payload. The windows family asks what C has no
/// call for.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn the_extended_oracle_agrees_with_long_double() {
    let directory = fixture_directory();
    let compared = FAMILIES.map(std::ffi::OsStr::new);
    let compared: Vec<_> = compared
        .into_iter()
        .filter(|family| *family != "windows")
        .collect();
    let mut arguments = vec!["generate".as_ref(), directory.path().as_ref()];
    arguments.extend(&compared);
    run_oracle(&arguments);
    let program = directory.path().join("long_double");
    let built = run_command(
        crate::support::clang()
            .args(["-std=gnu11", "-O1", "-Wall", "-Wextra", "-Werror"])
            .arg(extended_float_directory().join("long_double.c"))
            .args(["-lm", "-o"])
            .arg(&program),
    );
    assert!(built.status.success(), "{built:?}");
    for family in compared {
        let family = family.to_str().expect("an ASCII family name");
        let (asked, expected) = requests_and_replies(directory.path(), family);
        let requests = directory.path().join(family).with_extension("in");
        let output = run_command(Command::new(&program).arg(requests));
        assert!(output.status.success(), "{family}: {output:?}");
        let actual = String::from_utf8(output.stdout).expect("the replies are text");
        if let Some(difference) = first_difference(&asked, &expected, &actual) {
            panic!("{family}: {difference}");
        }
    }
}
