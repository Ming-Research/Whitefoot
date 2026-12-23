//! A compiled program on a clock the test sets [PRE-2].
//!
//! The link names the runtime's monotonic clock seam (`WF_FILE_MONOTONIC_NS`),
//! as the completion harness does, so the program's `now` and every deadline
//! read a value this test writes to a file. Time stands still until the test
//! moves it: a deadline ahead of the clock cannot pass however slow the host
//! is, and one the clock has reached passes without a wait of its length.

use super::*;
use std::os::unix::fs::FileExt;
use std::time::Duration;

use crate::native_test_support::{PROGRAM_DEADLINE, ProgramChild};

/// The clock file holds the time and then the number of times it was read,
/// each a native `u64`.
const HOST: &str = r#"
#define _GNU_SOURCE
#include <fcntl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdlib.h>
#include <unistd.h>

static int clock_file = -1;
static pthread_once_t clock_opened = PTHREAD_ONCE_INIT;

static void open_clock(void) { clock_file = open(getenv("WF_TEST_CLOCK"), O_RDWR); }

uint64_t wf_test_clock_ns(void) {
    uint64_t now = 0, reads = 0;
    pthread_once(&clock_opened, open_clock);
    if (pread(clock_file, &now, 8, 0) != 8 || pread(clock_file, &reads, 8, 8) != 8) abort();
    reads += 1;
    if (pwrite(clock_file, &reads, 8, 8) != 8) abort();
    return now;
}
"#;

const START: u64 = 5_000_000_000;
/// The program's two deadlines, this far after the instant it starts at. A
/// driver parks for the time left on the frozen clock, so both stay short.
const FIRST: u64 = START + 1_000_000;
const SECOND: u64 = START + 2_000_000;
/// Clock reads that show a read is parked on its deadline: starting one reads
/// the clock only a few times, and a driver waiting for it keeps reading.
const LOOKS: u64 = 8;

#[test]
fn a_compiled_program_reads_before_a_deadline_and_times_out_at_it() {
    let llvm = emit(include_bytes!(
        "../../../../tests/programs/deadline_on_test_clock.wf"
    ));
    let directory = test_directory();
    let program = build_linked_executable(
        &llvm,
        Some(HOST),
        &["WF_FILE_MONOTONIC_NS=wf_test_clock_ns".to_owned()],
        &directory,
    );
    for native_ring in [true, false] {
        let path = directory.join("clock");
        std::fs::write(&path, [0_u8; 16]).expect("create the clock file");
        let clock = std::fs::OpenOptions::new()
            .read(true)
            .write(true)
            .open(&path)
            .expect("open the clock file");
        let set = |now: u64| {
            clock
                .write_all_at(&now.to_ne_bytes(), 0)
                .expect("set the clock");
        };
        let reads = || {
            let mut bytes = [0_u8; 8];
            clock
                .read_exact_at(&mut bytes, 8)
                .expect("read the clock's count");
            u64::from_ne_bytes(bytes)
        };
        set(START);
        let mut command = Command::new(&program);
        command
            .env("WF_TEST_CLOCK", &path)
            .env("WF_DRIVERS", "1")
            .env_remove("WF_IO_NO_NATIVE_RING")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        if !native_ring {
            command.env("WF_IO_NO_NATIVE_RING", "1");
        }
        let mut child = ProgramChild::spawn(&mut command).expect("spawn the program");
        let mut input = child.take_stdin().expect("piped standard input");
        // The program writes one byte as it reaches each step. One that ends
        // early writes no more, and its exit status names the failed check.
        let reached = |child: &ProgramChild, step: usize| {
            child.stdout_reaches(step, PROGRAM_DEADLINE / 2).is_ok()
        };
        // Returns once the runtime has read the clock `LOOKS` more times, so
        // the next change of the clock or of the input finds the read waiting.
        let parked = |child: &mut ProgramChild| {
            let seen = reads() + LOOKS;
            while reads() < seen && child.try_wait().expect("the program runs").is_none() {
                std::thread::sleep(Duration::from_millis(1));
            }
        };
        if reached(&child, 1) {
            // One nanosecond before the first deadline, seen by the runtime
            // before the byte arrives.
            set(FIRST - 1);
            parked(&mut child);
            // A program that already ended has closed its input.
            let _ = input.write_all(b"a");
            if reached(&child, 2) {
                // The second deadline, with nothing to read until it passed.
                // The read waits before the clock reaches it: one that starts
                // at its deadline ends without the runtime expiring a wait.
                parked(&mut child);
                set(SECOND);
                if reached(&child, 3) {
                    let _ = input.write_all(b"b");
                }
            }
        }
        let output = child.wait_with_output().expect("the program ends");
        assert_eq!(
            output.status.code(),
            Some(0),
            "native ring: {native_ring}: {output:?}"
        );
        assert_eq!(output.stdout, b"...", "native ring: {native_ring}");
    }
    std::fs::remove_dir_all(directory).expect("remove the test directory");
}
