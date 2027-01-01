#![forbid(unsafe_code)]

mod canonical_corpus;
mod doc_examples;
#[cfg(windows)]
mod native_windows;
mod receipt_coverage;
mod support;

/// The compiler under test: the test-only `WHITEFOOT_TEST_COMPILER` names a
/// compiler other than the one Cargo built, as the one inside an installed
/// package, and none selects the built one.
pub(crate) fn compiler_under_test() -> std::path::PathBuf {
    std::env::var_os("WHITEFOOT_TEST_COMPILER").map_or_else(
        || std::path::PathBuf::from(env!("CARGO_BIN_EXE_whitefootc")),
        std::path::PathBuf::from,
    )
}

#[cfg_attr(windows, allow(dead_code))]
mod conformance {
    #[cfg(unix)]
    mod adapter;
    pub(super) mod corpus;
    mod file_replacement;
    mod json;
}

mod programs {
    /// [DIAG-3, OP-5] Both kept blocks declare x, which the enclosing
    /// block also declares. The middle condition alone can be deleted.
    #[test]
    fn deletion_lists_both_identical_tests_around_a_safe_edit() {
        let manual = "  if n == 0_u64 {\n    let x = n;\n    set y = x;\n  }\n";
        let edit = "  if n != 0_u64 {\n    return 3_u64;\n  }\n";
        let program = |middle: &str| {
            format!(
                "fn pick(n: u64) -> result: u64 pure contract {{\n  requires n == 0_u64;\n}} {{\n  let y = n;\n{manual}{middle}{manual}  let x = y;\n  return x;\n}}\n\nfn main() -> status: std::process::ExitStatus pure {{\n  return std::process::exit_status(code: 0_u8);\n}}\n"
            )
        };
        let directory = support::fixture_directory();
        let path = directory.write_nested("pick.wf", program(edit).as_bytes());
        let output = crate::support::run_command(
            std::process::Command::new(crate::compiler_under_test())
                .current_dir(directory.path())
                .args(["--delete-redundant", "pick.wf"]),
        );
        assert!(output.status.success(), "{output:?}");
        assert_eq!(
            std::fs::read_to_string(path).expect("edited source"),
            program("")
        );
        let listed = String::from_utf8(output.stdout).expect("the report");
        assert_eq!(listed.matches("if n == 0_u64").count(), 2, "{listed}");
    }

    #[cfg(unix)]
    mod binary;
    #[cfg(target_os = "linux")]
    mod busy_driver;
    #[cfg(unix)]
    mod cache_slot_corners;
    #[cfg(unix)]
    mod cache_slots;
    mod containers;
    #[cfg(unix)]
    mod contexts;
    mod driver_count;
    #[cfg(unix)]
    mod maps;
    #[cfg(unix)]
    mod timing;
    // The witness counts kernel rings, and only Linux runs two drivers.
    #[cfg(target_os = "linux")]
    mod busy_ring_receive;
    #[cfg(unix)]
    mod extended_float;
    mod file_replacement;
    #[cfg(unix)]
    mod float_text;
    #[cfg(unix)]
    mod hashing;
    #[cfg(unix)]
    mod heap;
    mod host_paths;
    #[cfg(unix)]
    mod image;
    mod stop_signals;
    // The expected offsets name IANA zones, which POSIX `TZ` accepts and the
    // Windows C runtime's `TZ` format does not.
    #[cfg(unix)]
    mod local_time;
    mod memory;
    // POSIX `RLIMIT_NOFILE`, set through the shell's `ulimit`.
    mod network;
    #[cfg(unix)]
    mod numerics;
    #[cfg(unix)]
    mod open_files;
    mod open_read_paths;
    #[cfg(unix)]
    mod ordinary_io;
    #[cfg(unix)]
    mod package_fixtures;
    #[cfg(unix)]
    mod parallel;
    mod process_exit;
    #[cfg(unix)]
    mod raw_deflate;
    #[cfg(unix)]
    mod raw_deflate_vectors;
    #[cfg(unix)]
    mod runs;
    #[cfg(unix)]
    mod signal;
    #[cfg(unix)]
    mod stream;
    #[cfg_attr(windows, allow(dead_code))]
    pub(crate) mod support;
    #[cfg(unix)]
    mod text;
    #[cfg(windows)]
    mod windows;
    // These traversal fixtures require POSIX byte names and mode-bit denial.
    // Windows has its own production namespace fixture in the native group.
    #[cfg(unix)]
    mod traversal;
    #[cfg(unix)]
    mod wfgrep;
    mod wfgrep_hosts;
    #[cfg(unix)]
    mod wide_scan;
}
