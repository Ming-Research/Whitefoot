//! Owned native test processes with byte-preserving output and deadlines.
use std::io::{Read, Write};
use std::process::{Child, ChildStdin, Command, ExitStatus, Output, Stdio};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

/// How long a test lets a program run before it stops the program and fails:
/// far past any test program's time, so it stops a program that never
/// finishes.
pub(crate) const PROGRAM_DEADLINE: Duration = Duration::from_secs(60);

/// When the reading thread saw the program's output reach the count asked
/// for, and how long that thread had by then waited for a processor, where
/// the host says.
pub(crate) struct Reached {
    #[allow(dead_code)] // Only a case that times its input reads these.
    pub(crate) at: Instant,
    #[allow(dead_code)]
    pub(crate) waited: Option<Duration>,
}

/// How long the calling thread has been runnable without a processor.
fn thread_waited() -> Option<Duration> {
    if !cfg!(target_os = "linux") {
        return None;
    }
    let text = std::fs::read_to_string("/proc/thread-self/schedstat").ok()?;
    let nanoseconds = text.split_whitespace().nth(1)?.parse().ok()?;
    Some(Duration::from_nanos(nanoseconds))
}

/// A test owns its process group, continuously drains both output channels,
/// and reaps it on success, timeout or panic. This bounds native test execution,
/// not any source-language proof or acceptance decision.
pub struct ProgramChild {
    child: Child,
    output: Option<std::thread::JoinHandle<std::io::Result<Vec<u8>>>>,
    seen: Arc<Seen>,
    errors: Option<std::thread::JoinHandle<std::io::Result<Vec<u8>>>>,
    deadline: Instant,
}

/// What a child's standard output has shown so far, shared between the thread
/// that drains it and the test that waits for a line while the child runs.
#[derive(Default)]
pub(crate) struct Seen {
    state: Mutex<(Vec<u8>, bool)>,
    changed: Condvar,
}

impl Seen {
    pub(crate) fn push(&self, chunk: &[u8]) {
        let mut state = self.state.lock().expect("the output record");
        state.0.extend_from_slice(chunk);
        self.changed.notify_all();
    }

    /// Records that the output ended: nothing more will arrive.
    pub(crate) fn finish(&self) {
        let mut state = self.state.lock().expect("the output record");
        state.1 = true;
        self.changed.notify_all();
    }

    /// Waits at most `within` until the output holds `length` bytes. An output
    /// that ended or a wait that ran out before then gives what it held.
    #[allow(dead_code)] // Only the unit tests wait for a count of bytes.
    pub(crate) fn reaches(&self, length: usize, within: Duration) -> Result<(), Vec<u8>> {
        self.wait_for(within, |output| (output.len() >= length).then_some(()))
    }

    /// The first line of the output without its line feed, waiting at most
    /// `within` for it. An output that ended or a wait that ran out without a
    /// complete line gives what the output held, so the failure can say it.
    pub(crate) fn first_line(&self, within: Duration) -> Result<Vec<u8>, Vec<u8>> {
        self.wait_for(within, |output| {
            let end = output.iter().position(|byte| *byte == b'\n')?;
            Some(output[..end].to_vec())
        })
    }

    /// Waits at most `within` until `found` gives a value from the output. An
    /// output that ended or a wait that ran out before then gives what it held.
    fn wait_for<T>(
        &self,
        within: Duration,
        found: impl Fn(&[u8]) -> Option<T>,
    ) -> Result<T, Vec<u8>> {
        let deadline = Instant::now() + within;
        let mut state = self.state.lock().expect("the output record");
        loop {
            if let Some(value) = found(&state.0) {
                return Ok(value);
            }
            let remaining = deadline.saturating_duration_since(Instant::now());
            if state.1 || remaining.is_zero() {
                return Err(state.0.clone());
            }
            state = self
                .changed
                .wait_timeout(state, remaining)
                .expect("the output record")
                .0;
        }
    }
}

impl ProgramChild {
    /// The first line the child has written to its standard output, waiting
    /// at most `within` while the child keeps running; the error holds what
    /// the output held when no complete line came.
    pub(crate) fn first_stdout_line(&self, within: Duration) -> Result<Vec<u8>, Vec<u8>> {
        self.seen.first_line(within)
    }

    /// Waits at most `within`, while the child keeps running, until it has
    /// written `length` bytes to its standard output.
    #[allow(dead_code)] // Only the unit tests wait for a count of bytes.
    pub(crate) fn stdout_reaches(&self, length: usize, within: Duration) -> Result<(), Vec<u8>> {
        self.seen.reaches(length, within)
    }

    pub(crate) fn spawn(command: &mut Command) -> std::io::Result<Self> {
        Self::spawn_with_limit(command, PROGRAM_DEADLINE)
    }

    pub(crate) fn spawn_with_limit(
        command: &mut Command,
        limit: Duration,
    ) -> std::io::Result<Self> {
        Self::spawn_reporting_output(command, limit, None)
    }

    /// Spawns as [`Self::spawn`] and reports through the returned receiver
    /// when the program first writes to its standard output, so a test can
    /// time an event from the program's own progress rather than from its
    /// spawn, which a loaded host may delay without bound.
    pub(crate) fn spawn_signalling_first_output(
        command: &mut Command,
    ) -> std::io::Result<(Self, std::sync::mpsc::Receiver<Reached>)> {
        Self::spawn_signalling_output(command, 1)
    }

    /// Spawns as [`Self::spawn`] and reports through the returned receiver
    /// once the program has written `bytes` bytes to its standard output, so a
    /// program can mark a later point of its progress by its output.
    pub(crate) fn spawn_signalling_output(
        command: &mut Command,
        bytes: usize,
    ) -> std::io::Result<(Self, std::sync::mpsc::Receiver<Reached>)> {
        let (sender, receiver) = std::sync::mpsc::channel();
        let child = Self::spawn_reporting_output(command, PROGRAM_DEADLINE, Some((bytes, sender)))?;
        Ok((child, receiver))
    }

    fn spawn_reporting_output(
        command: &mut Command,
        limit: Duration,
        output_reached: Option<(usize, std::sync::mpsc::Sender<Reached>)>,
    ) -> std::io::Result<Self> {
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            command.process_group(0);
        }
        #[cfg(windows)]
        {
            use std::os::windows::process::CommandExt;
            command.creation_flags(0x0000_0200); // CREATE_NEW_PROCESS_GROUP
        }
        let mut child = start_when_not_busy(command)?;
        fn drain(
            reader: impl Read + Send + 'static,
            reached: Option<(usize, std::sync::mpsc::Sender<Reached>)>,
            seen: Option<Arc<Seen>>,
        ) -> std::thread::JoinHandle<std::io::Result<Vec<u8>>> {
            std::thread::spawn(move || collect_output(reader, reached, seen))
        }
        let seen = Arc::new(Seen::default());
        Ok(Self {
            output: child
                .stdout
                .take()
                .map(|stdout| drain(stdout, output_reached, Some(Arc::clone(&seen)))),
            seen,
            errors: child.stderr.take().map(|stderr| drain(stderr, None, None)),
            child,
            deadline: Instant::now() + limit,
        })
    }

    /// The child's standard input, when its command piped one.
    pub(crate) fn take_stdin(&mut self) -> Option<ChildStdin> {
        self.child.stdin.take()
    }

    /// The operating system's identifier of the running process.
    pub fn id(&self) -> u32 {
        self.child.id()
    }

    pub fn try_wait(&mut self) -> std::io::Result<Option<ExitStatus>> {
        let status = self.child.try_wait()?;
        if status.is_none() && Instant::now() >= self.deadline {
            self.terminate();
            return Err(std::io::Error::new(
                std::io::ErrorKind::TimedOut,
                "native test child exceeded its deadline",
            ));
        }
        Ok(status)
    }

    fn terminate(&mut self) {
        if self.child.try_wait().ok().flatten().is_some() {
            return;
        }
        #[cfg(unix)]
        #[allow(clippy::disallowed_methods, reason = "stops the managed process group")]
        let _ = Command::new("/bin/kill")
            .args(["-KILL", "--", &format!("-{}", self.child.id())])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
        #[cfg(windows)]
        #[allow(clippy::disallowed_methods, reason = "stops the managed process group")]
        let _ = Command::new("taskkill")
            .args(["/T", "/F", "/PID", &self.child.id().to_string()])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status();
        let _ = self.child.kill();
        let _ = self.child.wait();
    }

    pub fn wait_with_output(mut self) -> std::io::Result<Output> {
        let status = loop {
            if let Some(status) = self.try_wait()? {
                break status;
            }
            std::thread::sleep(Duration::from_millis(5));
        };
        fn collected(
            thread: Option<std::thread::JoinHandle<std::io::Result<Vec<u8>>>>,
        ) -> std::io::Result<Vec<u8>> {
            match thread {
                None => Ok(Vec::new()),
                Some(thread) => thread.join().expect("output reader thread"),
            }
        }
        Ok(Output {
            status,
            stdout: collected(self.output.take())?,
            stderr: collected(self.errors.take())?,
        })
    }
}

impl Drop for ProgramChild {
    fn drop(&mut self) {
        if !std::thread::panicking() {
            self.terminate();
            return;
        }
        let pid = self.child.id();
        let status = self.child.try_wait();
        let mut diagnostics = std::io::stderr().lock();
        let _ = writeln!(
            diagnostics,
            "native test panic cleanup: child PID {pid}, pre-cleanup try_wait: {status:?}; \
             cleanup may terminate a running child"
        );
        self.terminate();
        // The readers see EOF shortly after the child exits; give them a
        // bounded moment so the diagnostics usually carry the output, while a
        // descendant that still holds a pipe cannot stall cleanup.
        let deadline = std::time::Instant::now() + std::time::Duration::from_millis(500);
        while std::time::Instant::now() < deadline
            && [&self.output, &self.errors]
                .iter()
                .any(|reader| reader.as_ref().is_some_and(|thread| !thread.is_finished()))
        {
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
        for (channel, thread) in [
            ("stdout", self.output.take()),
            ("stderr", self.errors.take()),
        ] {
            match thread {
                None => {
                    let _ = writeln!(
                        diagnostics,
                        "native test panic cleanup: child PID {pid} {channel} was not captured"
                    );
                }
                Some(thread) if !thread.is_finished() => {
                    // A descendant may still hold the pipe after the direct
                    // child exits. Panic diagnostics must not wait for EOF.
                    let _ = writeln!(
                        diagnostics,
                        "native test panic cleanup: child PID {pid} {channel} reader has not \
                         finished; output unavailable without blocking cleanup"
                    );
                }
                Some(thread) => match thread.join() {
                    Ok(Ok(bytes)) => {
                        let _ = writeln!(
                            diagnostics,
                            "native test panic cleanup: child PID {pid} {channel} collected after \
                             cleanup ({} bytes, escaped): {}",
                            bytes.len(),
                            bytes.escape_ascii()
                        );
                    }
                    Ok(Err(error)) => {
                        let _ = writeln!(
                            diagnostics,
                            "native test panic cleanup: child PID {pid} {channel} reader failed: {error}"
                        );
                    }
                    Err(_) => {
                        let _ = writeln!(
                            diagnostics,
                            "native test panic cleanup: child PID {pid} {channel} reader panicked"
                        );
                    }
                },
            }
        }
    }
}

/// Starts `command`, starting it again for as long as the kernel refuses it
/// because the program file is open for writing.
///
/// Linux refuses to start a file that anyone has open for writing (ETXTBSY,
/// "Text file busy"). A test that has just written or copied the file has
/// closed its own write end, but a child that another thread forked meanwhile
/// holds a copy of it until the child execs: the test's own children, and the
/// clang the compiler library starts inside the test process, which no lock
/// of the tests could keep apart. A refused start has run nothing, so starting
/// again has no effect of its own, and a start that is no longer refused shows
/// that no copy is left and none can appear: later forks do not hold a closed
/// write end. The deadline bounds a hang, not a verdict.
fn start_when_not_busy(command: &mut Command) -> std::io::Result<Child> {
    let deadline = Instant::now() + PROGRAM_DEADLINE;
    loop {
        #[allow(
            clippy::disallowed_methods,
            reason = "the managed process owns its child"
        )]
        let started = command.spawn();
        match started {
            Err(error)
                if error.kind() == std::io::ErrorKind::ExecutableFileBusy
                    && Instant::now() < deadline =>
            {
                std::thread::sleep(Duration::from_millis(1));
            }
            other => return other,
        }
    }
}

/// Writes an executable script at `path` and returns once the file can be
/// started. For a script that the program under test starts, such as the
/// stand-in clang of a package: that start is not the test's own, so
/// [`start_when_not_busy`] cannot wait for it. The script must be harmless to
/// run one more time than the test runs it.
#[cfg(unix)]
pub(crate) fn write_executable(path: &std::path::Path, text: &str) {
    use std::os::unix::fs::PermissionsExt;
    std::fs::write(path, text).expect("write a script");
    std::fs::set_permissions(path, std::fs::Permissions::from_mode(0o755))
        .expect("make the script executable");
    match output_within(Command::new(path).arg("--version"), Duration::from_secs(30)) {
        Ok(_) => {}
        Err(error) => panic!("cannot start {}: {error}", path.display()),
    }
}

/// Runs `command` as `Command::output` does, with no standard input and both
/// outputs captured, as an owned process that is stopped once `limit` has
/// passed and then answers `TimedOut`.
pub(crate) fn output_within(command: &mut Command, limit: Duration) -> std::io::Result<Output> {
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    ProgramChild::spawn_with_limit(command, limit)?.wait_with_output()
}

pub(crate) fn run_command(command: &mut Command) -> Output {
    output_within(command, PROGRAM_DEADLINE)
        .unwrap_or_else(|error| panic!("run native test command: {error}"))
}

/// Makes a blocking call again while a signal interrupts it. Every other result,
/// a timeout included, is returned as the call gave it.
pub(crate) fn retry_interrupted<T>(
    mut call: impl FnMut() -> std::io::Result<T>,
) -> std::io::Result<T> {
    loop {
        match call() {
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}

/// Reads one output channel to its end and keeps every byte. Each chunk goes to
/// `seen` as it arrives, `reached` is signalled once its count of bytes has
/// arrived, and an error ends the channel.
fn collect_output(
    mut reader: impl Read,
    mut reached: Option<(usize, std::sync::mpsc::Sender<Reached>)>,
    seen: Option<Arc<Seen>>,
) -> std::io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let mut chunk = [0_u8; 4096];
    loop {
        let read = match retry_interrupted(|| reader.read(&mut chunk)) {
            Ok(read) => read,
            Err(error) => {
                if let Some(seen) = &seen {
                    seen.finish();
                }
                return Err(error);
            }
        };
        if read == 0 {
            if let Some(seen) = &seen {
                seen.finish();
            }
            return Ok(bytes);
        }
        bytes.extend_from_slice(&chunk[..read]);
        if let Some(seen) = &seen {
            seen.push(&chunk[..read]);
        }
        if reached
            .as_ref()
            .is_some_and(|(count, _)| bytes.len() >= *count)
            && let Some((_, sender)) = reached.take()
        {
            let at = Instant::now();
            let _ = sender.send(Reached {
                at,
                waited: thread_waited(),
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{collect_output, retry_interrupted};
    use std::collections::VecDeque;
    use std::io::{ErrorKind, Read};

    /// Runs `retry_interrupted` over scripted results and returns its result with
    /// the number of calls it made.
    fn scripted_call(results: Vec<std::io::Result<usize>>) -> (std::io::Result<usize>, usize) {
        let mut results = results.into_iter();
        let mut calls = 0;
        let result = retry_interrupted(|| {
            calls += 1;
            results.next().expect("the call is scripted")
        });
        (result, calls)
    }

    fn interrupted() -> std::io::Error {
        std::io::Error::from(ErrorKind::Interrupted)
    }

    #[test]
    fn an_interrupted_call_is_retried_until_it_completes() {
        let (result, calls) = scripted_call(vec![Err(interrupted()), Err(interrupted()), Ok(2)]);
        assert_eq!(
            result.expect("the call completes after two interruptions"),
            2
        );
        assert_eq!(calls, 3, "each interruption is followed by one more call");

        let (result, calls) = scripted_call(vec![
            Err(interrupted()),
            Err(std::io::Error::from(ErrorKind::TimedOut)),
        ]);
        let error = result.expect_err("a timeout after an interruption is reported");
        assert_eq!(error.kind(), ErrorKind::TimedOut);
        assert_eq!(calls, 2, "a timeout is not retried");

        let (result, calls) = scripted_call(vec![Ok(0)]);
        assert_eq!(result.expect("the end of the stream"), 0);
        assert_eq!(calls, 1);
    }

    /// A reader that gives its scripted results in turn, then the end of the
    /// stream.
    struct Scripted(VecDeque<std::io::Result<Vec<u8>>>);

    impl Read for Scripted {
        fn read(&mut self, buffer: &mut [u8]) -> std::io::Result<usize> {
            match self.0.pop_front() {
                Some(Ok(bytes)) => {
                    buffer[..bytes.len()].copy_from_slice(&bytes);
                    Ok(bytes.len())
                }
                Some(Err(error)) => Err(error),
                None => Ok(0),
            }
        }
    }

    #[test]
    fn collect_output_keeps_the_bytes_around_an_interrupted_read() {
        let reader = Scripted(VecDeque::from([
            Err(std::io::Error::from(ErrorKind::Interrupted)),
            Ok(b"ab".to_vec()),
            Err(std::io::Error::from(ErrorKind::Interrupted)),
            Ok(b"c".to_vec()),
        ]));
        let bytes = collect_output(reader, None, None).expect("the output is read to its end");
        assert_eq!(bytes, b"abc");
    }

    #[test]
    fn collect_output_reports_an_error_other_than_an_interruption() {
        let reader = Scripted(VecDeque::from([
            Ok(b"a".to_vec()),
            Err(std::io::Error::from(ErrorKind::TimedOut)),
        ]));
        let error = collect_output(reader, None, None).expect_err("the timeout ends the output");
        assert_eq!(error.kind(), ErrorKind::TimedOut);
    }
}
