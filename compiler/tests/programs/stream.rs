//! The invocation's ordinary standard input stream, end to end [PRE-2].
//!
//! `stdin_echo.wf` reads the stream in `Inputs.stdin` to its end with `read_next` and
//! publishes every byte it observed, so one run exercises both halves of the
//! stream pair against a real host. The two shapes a standard input takes are
//! different runtime paths and both are run here: a pipe, whose end the writer
//! decides and whose reads may be short, and a redirected regular file, which
//! the kernel completes without a readiness wait.
//!
//! Each shape is run on both routes the host has. The shipped default reaches
//! the Linux completion ring, which carries the stream read as a read at
//! offset -1; `WF_IO_NO_NATIVE_RING` runs the same program through the shared
//! file adapter's own `read`. The two must agree byte for byte, because the
//! route is an implementation choice and not a language one.

use super::support::{build_program, compile_program, emitted_function};

/// Larger than the program's 4096-byte chunk, so every run makes several
/// `read_next` calls and the program's own loop, not one lucky call, is what
/// reaches the end.
fn payload() -> Vec<u8> {
    let mut bytes = Vec::with_capacity(10_000);
    for index in 0..10_000_u32 {
        bytes.push(u8::try_from(index % 251).expect("a byte"));
    }
    bytes
}

#[test]
fn the_stream_uses_ordinary_linked_calls_and_an_ordinary_inputs_argument() {
    let llvm = compile_program("stdin_echo.wf");
    // The source calls ordinary PRE-2 signatures. Native submission and join
    // belong to their linked bodies and cannot select a compiler call path. A
    // waiting host function is linked as its start and its finish, which the
    // calling frame suspends between (design/decisions/runtime/waiting-contexts.md).
    for (caller, callee) in [("main", "read_next"), ("publish_all", "write_once")] {
        let body = emitted_function(&llvm, caller);
        for (result, half) in [("i32", "start"), ("void", "finish")] {
            assert_eq!(
                body.matches(&format!("call {result} @wf_std.io.{callee}.{half}("))
                    .count(),
                1
            );
            assert_eq!(
                llvm.lines()
                    .filter(|line| line
                        .starts_with(&format!("declare {result} @wf_std.io.{callee}.{half}(")))
                    .count(),
                1
            );
        }
        assert!(!llvm.contains(&format!("@wf_std.io.{callee}(")));
    }
    assert!(!llvm.contains("call i32 @wf_std.fs.read_at.start("));
    assert!(!llvm.contains("@wf__completion_"));
    // Build initialization supplies one ordinary Inputs owner, then receives
    // the ordinary opaque ExitStatus through its result destination. The
    // launcher does not open either standard stream. The heap is ambient and
    // has no source spelling [STOR-8], so the entry call carries no store
    // argument beside the inputs.
    let entry = emitted_function(&llvm, "_main_body");
    assert!(entry.contains("call i32 @wf__ordinary_inputs(ptr %inputs, i32 %argc, ptr %argv)"));
    // The entry waits, so the launcher makes its frame in the root context,
    // with the no-op coroutine as its parent, and runs the root context.
    assert!(entry.contains("call ptr @\"wf_main\"(ptr %status, ptr %wf.parent, ptr %inputs)"));
    assert!(entry.contains("call void @wf__context_root_run(ptr %wf.root)"));
    assert!(!entry.contains("@open"));
}

#[test]
fn a_piped_standard_input_is_echoed_to_its_end_on_both_routes() {
    let llvm = compile_program("stdin_echo.wf");
    let program = build_program(&llvm);
    let bytes = payload();
    for native_ring in [true, false] {
        let output = program.run_with_piped_input(&bytes, native_ring);
        assert!(
            output.status.success(),
            "the echo must reach the end of a pipe (native ring: {native_ring}): {:?}",
            output.status
        );
        assert_eq!(output.stdout, bytes, "native ring: {native_ring}");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn a_redirected_file_is_echoed_to_its_end_on_both_routes() {
    let llvm = compile_program("stdin_echo.wf");
    let program = build_program(&llvm);
    let bytes = payload();
    for native_ring in [true, false] {
        let output = program.run_with_file_input(&bytes, native_ring);
        assert!(
            output.status.success(),
            "the echo must reach the end of a file (native ring: {native_ring}): {:?}",
            output.status
        );
        assert_eq!(output.stdout, bytes, "native ring: {native_ring}");
        assert!(output.stderr.is_empty());
    }
}

#[test]
fn an_empty_standard_input_reaches_its_end_without_publishing() {
    let llvm = compile_program("stdin_echo.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let output = program.run_with_piped_input(&[], native_ring);
        assert!(output.status.success(), "native ring: {native_ring}");
        assert!(output.stdout.is_empty(), "native ring: {native_ring}");
    }
}

/// [PRE-2] a read of standard input with a deadline ends once the clock has
/// reached it while the writer is still silent, with nothing read: the byte
/// the writer sends afterwards is what the next read receives. The byte is
/// sent 400 ms after the program reports, on standard output, that it is
/// about to read, so a host slow to start the program cannot deliver it
/// before the read. The shipped
/// route cancels the ring's read; without a ring a helper holds the read and
/// is interrupted. The program reports the first check that failed.
#[test]
fn a_deadline_ends_a_read_of_a_silent_writer_on_both_routes() {
    let llvm = compile_program("stdin_deadline.wf");
    let program = build_program(&llvm);
    let routes: &[bool] = if cfg!(windows) {
        &[true]
    } else {
        &[true, false]
    };
    for &native_ring in routes {
        let output = program.run_with_input_after_first_output(
            b"z",
            std::time::Duration::from_millis(400),
            native_ring,
            &[],
        );
        assert_eq!(
            output.status.code(),
            Some(0),
            "native ring: {native_ring}: {output:?}"
        );
        assert_eq!(output.stdout, b".", "native ring: {native_ring}");
        assert!(
            output.stderr.is_empty(),
            "native ring: {native_ring}: {output:?}"
        );
    }
}

/// [PRE-2] a read with a deadline still completes as soon as its bytes
/// arrive: a byte sent after a tenth of a second ends a read whose deadline is
/// ten seconds away, on both routes and with the helper pool pinned at zero,
/// where the read waits for the helper started for it rather than for its
/// deadline. A runtime that queued the read and left it to the deadline would
/// answer `DeadlinePassed` after ten seconds instead.
#[cfg(unix)]
#[test]
fn a_read_with_a_distant_deadline_completes_when_its_bytes_arrive() {
    let llvm = compile_program("stdin_before_deadline.wf");
    let program = build_program(&llvm);
    for (native_ring, settings) in [
        (true, &[][..]),
        (false, &[][..]),
        (false, &[("WF_IO_HELPERS", "0")][..]),
    ] {
        let started = std::time::Instant::now();
        let output = program.run_with_late_input_and_settings(
            b"z",
            std::time::Duration::from_millis(100),
            native_ring,
            settings,
        );
        assert_eq!(
            output.status.code(),
            Some(0),
            "native ring: {native_ring}, {settings:?}: {output:?}"
        );
        assert!(
            started.elapsed() < std::time::Duration::from_secs(5),
            "native ring: {native_ring}, {settings:?}: {:?}",
            started.elapsed()
        );
    }
}

/// [PRE-2] a deadline ends the read even when the helper pool is pinned at
/// zero: the waiting thread would otherwise be the queue's only engine and
/// make the read itself, waiting past the deadline for the late byte. The pool
/// grows by one helper for the bounded read, which a passed deadline
/// interrupts. The route without a ring is the one that queues a stream read
/// on these hosts.
#[cfg(unix)]
#[test]
fn a_deadline_ends_a_read_under_a_pool_pinned_at_zero() {
    let llvm = compile_program("stdin_deadline.wf");
    let program = build_program(&llvm);
    let output = program.run_with_input_after_first_output(
        b"z",
        std::time::Duration::from_millis(400),
        false,
        &[("WF_IO_HELPERS", "0")],
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert_eq!(output.stdout, b".");
    assert!(output.stderr.is_empty(), "{output:?}");
}
