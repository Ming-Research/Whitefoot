//! Ordinary std::net TCP functions over loopback peers.
//!
//! The same linked implementation may use the native engine or file adapter.
//! These private choices preserve bytes and outcomes. C2 removed PAR-3, so
//! the previous reverse-peer scheduling assertion and staged-lane shape
//! assertion are retired; the source fanout loop now serves peers in order.
//! Windows selects the existing hosted echo/refusal scope and the context
//! cases. The remaining POSIX scenarios keep their existing collection;
//! porting a harness does not silently add another host matrix for every
//! historical case.
//!
//! No test reserves a port and hands it to a program. A program that serves
//! a peer listens on the port the host chooses and reports it as `port=<port>`
//! on its standard output; a program that connects to itself reads its own
//! listener's address.

use std::io::{Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::time::{Duration, Instant};

#[cfg(unix)]
use whitefoot::{CompilerLimits, OverlapLowering, SourceInput};

use super::support::{
    CompiledProgram, ProgramChild, build_program, compile_program, compile_program_with_overlap,
};
#[cfg(target_os = "linux")]
use super::support::{build_app, fixture_directory};
#[cfg(unix)]
use super::support::{
    compile_and_run, compile_program_without_overlap, emitted_function, program_permission_ledger,
};
use crate::support::Seen;

/// The port a program reports on its standard output once it listens.
///
/// The program listens on the port the host chooses (it is invoked with port
/// 0) and writes `port=<port>` and a line feed to its standard output after it
/// reads the address its listener is bound to, so this side never reserves a
/// port and hands it over. The wait is bounded; a program that never reports
/// fails the case with what it did write.
fn reported_port(child: &ProgramChild) -> u16 {
    let line = child
        .first_stdout_line(Duration::from_secs(30))
        .unwrap_or_else(|seen| {
            panic!("the program reported no port line; its output so far: {seen:?}")
        });
    parse_port_line(&line)
}

/// The port a `port=<port>` line names; the one place that reads the line.
fn parse_port_line(line: &[u8]) -> u16 {
    let text = std::str::from_utf8(line).expect("the port line is text");
    let digits = text
        .strip_prefix("port=")
        .unwrap_or_else(|| panic!("the first output line is not a port line: {text:?}"));
    let port: u16 = digits
        .parse()
        .unwrap_or_else(|_| panic!("the port line names no port: {text:?}"));
    assert_ne!(port, 0, "the program reported the unchosen port: {text:?}");
    port
}

/// A program's first output line reaches the test while the program keeps
/// running and keeps writing: the line is given from the bytes seen so far,
/// before the output ends.
#[test]
fn the_first_output_line_is_given_while_the_output_is_open() {
    let seen = std::sync::Arc::new(Seen::default());
    let writer = std::sync::Arc::clone(&seen);
    let thread = std::thread::spawn(move || {
        writer.push(b"po");
        std::thread::sleep(Duration::from_millis(20));
        writer.push(b"rt=41\nand more that is no part of the line");
    });
    assert_eq!(
        seen.first_line(Duration::from_secs(20)),
        Ok(b"port=41".to_vec())
    );
    thread.join().expect("the writer thread");
    assert_eq!(parse_port_line(b"port=41"), 41);
}

/// An output that ends before a line feed, and a wait that runs out, both fail
/// at once with what was written, so a program that never reports its port
/// fails its case rather than hanging it.
#[test]
fn a_missing_first_output_line_fails_with_what_was_written() {
    let ended = Seen::default();
    ended.push(b"por");
    ended.finish();
    assert_eq!(
        ended.first_line(Duration::from_secs(20)),
        Err(b"por".to_vec())
    );
    let silent = Seen::default();
    silent.push(b"x");
    let started = Instant::now();
    assert_eq!(
        silent.first_line(Duration::from_millis(50)),
        Err(b"x".to_vec())
    );
    assert!(started.elapsed() < Duration::from_secs(10));
}

/// Connects to a program that is still starting.
///
/// The program binds its listener some time after the harness spawned it, so
/// the first attempts are refused. This retries for a bounded wall-clock span
/// and fails the case if the program never listened; nothing about the
/// program's own acceptance depends on it.
fn connect_when_ready(port: u16) -> TcpStream {
    connect_to_when_ready(SocketAddr::from(([127, 0, 0, 1], port)))
}

/// Connects to a program that is still starting, at the address it listens on.
fn connect_to_when_ready(address: SocketAddr) -> TcpStream {
    connect_to_when_ready_using(address, TcpStream::connect_timeout)
}

fn connect_to_when_ready_using(
    address: SocketAddr,
    mut connect: impl FnMut(&SocketAddr, Duration) -> std::io::Result<TcpStream>,
) -> TcpStream {
    let deadline = Instant::now() + Duration::from_secs(20);
    loop {
        let remaining = deadline.saturating_duration_since(Instant::now());
        assert!(
            !remaining.is_zero(),
            "connect to program at {address} exceeded the 20-second deadline"
        );
        match connect(&address, remaining) {
            Ok(stream) => return bounded_stream(stream),
            // A timeout may be reported after the handshake completed. Retrying
            // it could abandon a connection the program already admitted.
            Err(error)
                if error.kind() == std::io::ErrorKind::ConnectionRefused
                    && Instant::now() < deadline =>
            {
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(error) => panic!("connect to program at {address} failed: {error}"),
        }
    }
}

#[test]
fn readiness_does_not_retry_a_timeout_after_a_completed_handshake() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("listen for the readiness regression");
    let address = listener.local_addr().expect("the listener's address");
    let mut attempts = 0;
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        connect_to_when_ready_using(address, |address, timeout| {
            attempts += 1;
            let stream = TcpStream::connect_timeout(address, timeout)?;
            if attempts == 1 {
                drop(stream);
                Err(std::io::Error::new(
                    std::io::ErrorKind::TimedOut,
                    "timeout observed after a completed handshake",
                ))
            } else {
                Ok(stream)
            }
        })
    }));
    let failure = outcome.expect_err("a timeout must fail readiness");
    let message = failure
        .downcast_ref::<String>()
        .expect("readiness reports a formatted connection error");
    assert!(
        message.contains("timeout observed after a completed handshake"),
        "readiness must report the injected timeout: {message}"
    );
    assert_eq!(attempts, 1, "an admitted connection must not be replaced");
    listener
        .set_nonblocking(true)
        .expect("bound regression acceptance");
    let (accepted, _) = listener.accept().expect("the first connection was admitted");
    let mut accepted = bounded_stream(accepted);
    assert_eq!(
        retry_interrupted(|| accepted.read(&mut [0_u8; 1])).expect("read the abandoned connection"),
        0,
        "the admitted connection was abandoned before the timeout was reported"
    );
}

fn bounded_stream(stream: TcpStream) -> TcpStream {
    stream.set_nonblocking(false).expect("blocking peer socket");
    stream
        .set_read_timeout(Some(Duration::from_secs(10)))
        .expect("bound peer reads");
    stream
        .set_write_timeout(Some(Duration::from_secs(10)))
        .expect("bound peer writes");
    stream
}

/// Makes a blocking call again while a signal interrupts it. Every other result,
/// a timeout included, is returned as the call gave it.
fn retry_interrupted<T>(mut call: impl FnMut() -> std::io::Result<T>) -> std::io::Result<T> {
    loop {
        match call() {
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            other => return other,
        }
    }
}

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
    std::io::Error::from(std::io::ErrorKind::Interrupted)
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
        Err(std::io::Error::from(std::io::ErrorKind::TimedOut)),
    ]);
    let error = result.expect_err("a timeout after an interruption is reported");
    assert_eq!(error.kind(), std::io::ErrorKind::TimedOut);
    assert_eq!(calls, 2, "a timeout is not retried");

    let (result, calls) = scripted_call(vec![Ok(0)]);
    assert_eq!(result.expect("the end of the stream"), 0);
    assert_eq!(calls, 1);
}

fn accept_when_ready(listener: &TcpListener) -> TcpStream {
    listener
        .set_nonblocking(true)
        .expect("bound listener acceptance");
    let deadline = Instant::now() + Duration::from_secs(20);
    loop {
        match listener.accept() {
            Ok((stream, _)) => return bounded_stream(stream),
            Err(error)
                if error.kind() == std::io::ErrorKind::WouldBlock && Instant::now() < deadline =>
            {
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(error) => panic!("client did not connect within the test deadline: {error}"),
        }
    }
}

/// The exit code one finished child reported, with its diagnostics on failure.
fn finished(child: ProgramChild) -> (i32, Vec<u8>) {
    let output = child.wait_with_output().expect("wait for compiled program");
    assert!(
        output.stderr.is_empty(),
        "native program diagnostics: {output:?}"
    );
    (output.status.code().unwrap_or(-1), output.stdout)
}

fn payload() -> Vec<u8> {
    let mut bytes = Vec::with_capacity(10_000);
    for index in 0..10_000_u32 {
        bytes.push(u8::try_from(index % 251).expect("a byte"));
    }
    bytes
}

/// Runs one echo exchange against `tcp_echo.wf` and returns what came back
/// beside the program's own status.
fn echo_exchange(program: &CompiledProgram, native_ring: bool, bytes: &[u8]) -> (Vec<u8>, i32) {
    let child = program.spawn_on_route(native_ring, &[b"0"]);
    let port = reported_port(&child);
    let mut stream = connect_when_ready(port);
    stream.write_all(bytes).expect("send the payload");
    // The connection's receiving direction ends where this peer stops sending,
    // and the server's `receive_next` answers `ReadEnd` for exactly that
    //.
    stream.shutdown(Shutdown::Write).expect("stop sending");
    let mut returned = Vec::new();
    stream
        .read_to_end(&mut returned)
        .expect("read the echoed bytes");
    drop(stream);
    let (status, _) = finished(child);
    (returned, status)
}

#[cfg(unix)]
#[test]
fn ipv4_checksum_uses_one_slice_consumer_for_static_and_runtime_storage() {
    let llvm = compile_program("ipv4_checksum.wf");
    let checksum = emitted_function(&llvm, "ipv4_checksum");
    let main = emitted_function(&llvm, "main");
    // The discharged slice reads emit no bounds branch; the loop invariants
    // establish the address domains before the element addresses form.
    assert!(checksum.contains("getelementptr inbounds i8"));
    assert!(!checksum.contains("call void @wf__heap_give"));
    assert_eq!(main.matches("call i16 @wf_ipv4_checksum").count(), 2);
    // B7c4b-1: the runtime copy of the header is a run taken from one bump
    // extent reserved in this activation's frame, so the program reaches the
    // host allocator on no path at all and every validation-failure return
    // leaves the extent with the frame. The free this assertion used to count
    // was the heap buffer's, and there is no heap buffer any more.
    assert!(!main.contains("call void @wf__heap_give"));
    assert!(!llvm.contains("call ptr @wf__heap_take"));

    let output = compile_and_run(&llvm);
    assert!(output.status.success());
    assert!(output.stdout.is_empty());
    assert!(output.stderr.is_empty());
}

#[cfg(unix)]
#[test]
fn tcp_calls_use_ordinary_linked_declarations() {
    let llvm = compile_program("tcp_echo.wf");
    for name in [
        "tcp_listen",
        "tcp_accept",
        "receive_next",
        "send_once",
        "close_listener",
        "close_receive",
        "close_send",
    ] {
        // A waiting host function is linked as its start and its finish, the
        // two halves a waiting frame suspends between
        // (design/compiler/waiting-contexts.md); nothing calls a
        // blocking whole.
        assert!(
            llvm.contains(&format!("call i32 @wf_std.net.{name}.start(")),
            "missing ordinary start {name}"
        );
        assert!(
            llvm.contains(&format!("call void @wf_std.net.{name}.finish(")),
            "missing ordinary finish {name}"
        );
        assert!(
            llvm.contains(&format!("declare i32 @wf_std.net.{name}.start(")),
            "missing ordinary declaration {name}"
        );
        assert!(
            !llvm.contains(&format!("@wf_std.net.{name}(")),
            "a blocking call of {name}"
        );
    }
    assert!(!llvm.contains("@wf__completion_"));
}

#[test]
fn a_loopback_echo_preserves_all_bytes_and_half_close_on_both_routes() {
    let bytes = payload();
    for parallel in [false, true] {
        let llvm = if parallel {
            compile_program_with_overlap("tcp_echo.wf")
        } else {
            compile_program("tcp_echo.wf")
        };
        let program = build_program(&llvm);
        for native_ring in [true, false] {
            for bytes in [bytes.as_slice(), &[]] {
                let (returned, status) = echo_exchange(&program, native_ring, bytes);
                assert_eq!(
                    status, 0,
                    "parallel: {parallel}, native ring: {native_ring}"
                );
                assert_eq!(
                    returned, bytes,
                    "parallel: {parallel}, native ring: {native_ring}"
                );
            }
        }
    }
}

/// [PRE-2] An accepted connection reports its peer and its own end:
/// `tcp_addresses.wf` reads the peer `tcp_accept` returned and the local
/// address `local_address` reports, spells both as Redis's CLIENT LIST spells
/// `addr` and `laddr`, and sends that line back. This side's own view of the
/// same connection is the independent oracle: its local address is the
/// program's peer, and its peer address is the program's own end, the port
/// the harness chose.
#[test]
fn an_accepted_connection_reports_its_peer_and_its_own_end_on_both_routes() {
    let llvm = compile_program("tcp_addresses.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let child = program.spawn_on_route(native_ring, &[b"0"]);
        let port = reported_port(&child);
        let mut stream = connect_when_ready(port);
        let local = stream.local_addr().expect("this side's own address");
        let peer = stream.peer_addr().expect("the program's address");
        let mut reported = String::new();
        stream
            .read_to_string(&mut reported)
            .expect("read the reported endpoints");
        drop(stream);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
        assert_eq!(
            peer,
            SocketAddr::from(([127, 0, 0, 1], port)),
            "native ring: {native_ring}"
        );
        assert_ne!(local.port(), port, "native ring: {native_ring}");
        assert_eq!(
            reported,
            format!("addr={local} laddr={peer}\n"),
            "native ring: {native_ring}"
        );
    }
}

/// Sixteen bytes that differ from one call to the next, so that a listener
/// which echoes them back is one that received them from this call.
fn fresh_token() -> [u8; 16] {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("the host clock is past 1970")
        .as_nanos();
    let mut state = nanos as u64 ^ ((nanos >> 64) as u64) ^ 0x9e37_79b9_7f4a_7c15;
    let mut token = [0_u8; 16];
    for byte in token.iter_mut() {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        *byte = (state >> 24) as u8;
    }
    token
}

/// [PRE-2] A listener opened on port 0 reports the port the host chose:
/// `tcp_listener_address.wf` connects to a listener this test holds, listens
/// on 127.0.0.1 port 0, reads its own port with `listener_address`, and sends
/// that port over the connection as decimal text. This test then connects to
/// the reported port and sends a token that differs on every call; the program
/// accepts on its own listener and echoes what arrives. The token coming back
/// whole is what shows that the reported port is the one the program's own
/// listener is bound to, which this side's view of its own connection to that
/// port cannot show, since that connection reaches whatever listens there. The
/// port is never reserved outside the program: this side holds the first
/// listener for the whole run.
#[test]
fn a_listener_reports_the_port_the_host_chose_on_both_routes() {
    let llvm = compile_program("tcp_listener_address.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let held = TcpListener::bind("127.0.0.1:0").expect("hold a loopback listener");
        let held_port = held.local_addr().expect("the held listener's address").port();
        let text = held_port.to_string();
        let child = program.spawn_on_route(native_ring, &[text.as_bytes()]);
        let mut report = accept_when_ready(&held);
        let mut line = Vec::new();
        let mut byte = [0_u8; 1];
        while line.last() != Some(&b'\n') {
            assert!(line.len() < 16, "the report is a short line: {line:?}");
            let count =
                retry_interrupted(|| report.read(&mut byte)).expect("read the reported port");
            assert_eq!(count, 1, "the report ended before its line feed: {line:?}");
            line.push(byte[0]);
        }
        let reported: u16 = std::str::from_utf8(&line[..line.len() - 1])
            .expect("the report is text")
            .parse()
            .expect("the report is one decimal port");
        assert_ne!(reported, 0, "native ring: {native_ring}");
        assert_ne!(reported, held_port, "native ring: {native_ring}");
        let mut stream = connect_to_when_ready(SocketAddr::from(([127, 0, 0, 1], reported)));
        let token = fresh_token();
        stream.write_all(&token).expect("send the token");
        stream
            .shutdown(Shutdown::Write)
            .expect("end this side's sending");
        let mut echoed = Vec::new();
        stream
            .read_to_end(&mut echoed)
            .expect("read the echoed token");
        drop(stream);
        drop(report);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
        assert_eq!(echoed, token, "native ring: {native_ring}");
    }
}

/// [PRE-2] A listener opened on the IPv6 loopback with port 0 reports the
/// port the host chose, and its address is `::1`: `tcp_listener_address_v6.wf`
/// does what `tcp_listener_address.wf` does with a listener on `::1`, and
/// answers a nonzero exit code when the address `listener_address` reports is
/// not the IPv6 loopback. The token this side sends to `[::1]:<reported>` comes
/// back only from the program's own listener. A host without an IPv6 loopback
/// skips the case, since the program could not listen there.
#[test]
fn an_ipv6_listener_reports_the_port_the_host_chose_on_both_routes() {
    if !has_ipv6_loopback() {
        eprintln!("skipped: this host has no IPv6 loopback to bind");
        return;
    }
    let llvm = compile_program("tcp_listener_address_v6.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let held = TcpListener::bind("127.0.0.1:0").expect("hold a loopback listener");
        let held_port = held.local_addr().expect("the held listener's address").port();
        let text = held_port.to_string();
        let child = program.spawn_on_route(native_ring, &[text.as_bytes()]);
        let mut report = accept_when_ready(&held);
        let mut line = Vec::new();
        let mut byte = [0_u8; 1];
        while line.last() != Some(&b'\n') {
            assert!(line.len() < 16, "the report is a short line: {line:?}");
            let count =
                retry_interrupted(|| report.read(&mut byte)).expect("read the reported port");
            assert_eq!(count, 1, "the report ended before its line feed: {line:?}");
            line.push(byte[0]);
        }
        let reported: u16 = std::str::from_utf8(&line[..line.len() - 1])
            .expect("the report is text")
            .parse()
            .expect("the report is one decimal port");
        assert_ne!(reported, 0, "native ring: {native_ring}");
        let mut stream = connect_to_when_ready(SocketAddr::new(
            std::net::Ipv6Addr::LOCALHOST.into(),
            reported,
        ));
        let token = fresh_token();
        stream.write_all(&token).expect("send the token");
        stream
            .shutdown(Shutdown::Write)
            .expect("end this side's sending");
        let mut echoed = Vec::new();
        stream
            .read_to_end(&mut echoed)
            .expect("read the echoed token");
        drop(stream);
        drop(report);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
        assert_eq!(echoed, token, "native ring: {native_ring}");
    }
}

/// Whether this host has an IPv6 loopback a program can listen on. Nothing
/// learned here reaches a program: the probe's listener closes at once, and
/// the program chooses its own port.
fn has_ipv6_loopback() -> bool {
    TcpListener::bind("[::1]:0").is_ok()
}

/// One endpoint spelled as `tcp_addresses_v6.wf` spells it: the eight groups
/// of an IPv6 address in decimal, then the port, joined by colons.
fn v6_endpoint_line(address: SocketAddr) -> String {
    match address {
        SocketAddr::V6(v6) => {
            let mut text = String::new();
            for group in v6.ip().segments() {
                text.push_str(&format!("{group}:"));
            }
            text.push_str(&v6.port().to_string());
            text
        }
        SocketAddr::V4(_) => "?".to_string(),
    }
}

/// [PRE-2] An accepted IPv6 connection reports its peer and its own end:
/// `tcp_addresses_v6.wf` listens on `::1`, reads the peer `tcp_accept`
/// returned through `socket_address_ip` and `socket_address_port`, reads the
/// local address `local_address` reports the same way, and sends both back as
/// decimal groups. This side's own view of the same connection is the
/// independent oracle, spelled by the standard library's `Ipv6Addr::segments`.
/// A host without an IPv6 loopback skips the case, since the program could
/// not listen there.
#[test]
fn an_accepted_ipv6_connection_reports_its_peer_and_its_own_end_on_both_routes() {
    if !has_ipv6_loopback() {
        eprintln!("skipped: this host has no IPv6 loopback to bind");
        return;
    }
    let llvm = compile_program("tcp_addresses_v6.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let child = program.spawn_on_route(native_ring, &[b"0"]);
        let port = reported_port(&child);
        let expected = SocketAddr::new(std::net::Ipv6Addr::LOCALHOST.into(), port);
        let mut stream = connect_to_when_ready(expected);
        let local = stream.local_addr().expect("this side's own address");
        let peer = stream.peer_addr().expect("the program's address");
        let mut reported = String::new();
        stream
            .read_to_string(&mut reported)
            .expect("read the reported endpoints");
        drop(stream);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
        assert_eq!(peer, expected, "native ring: {native_ring}");
        assert_ne!(local.port(), port, "native ring: {native_ring}");
        assert_eq!(
            reported,
            format!(
                "addr={} laddr={}\n",
                v6_endpoint_line(local),
                v6_endpoint_line(peer)
            ),
            "native ring: {native_ring}"
        );
    }
}

#[cfg(unix)]
#[test]
fn a_peer_that_resets_reaches_the_program_as_its_own_outcome_on_both_routes() {
    let llvm = compile_program("tcp_echo.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let child = program.spawn_on_route(native_ring, &[b"0"]);
        let port = reported_port(&child);
        let mut stream = connect_when_ready(port);
        // Small enough that this peer's own send completes without waiting
        // for anything, and never read back: the program echoes it into this
        // socket's receive queue, and a host closing a connection whose
        // receive queue still holds data sends a reset rather than a graceful
        // end. That is the reset the program then observes. The peek is what
        // makes the queue hold data at the close: a close that raced ahead of
        // the echo would send a graceful end instead, which the program then
        // reads as the direction's end before any reset reaches it, and a
        // receive the submitting thread answers at once made that race real
        // on the macOS runner.
        let bytes = vec![7_u8; 64 * 1024];
        stream.write_all(&bytes).expect("send the payload");
        let local = stream.local_addr();
        let peer = stream.peer_addr();
        let peeked = stream.peek(&mut [0_u8; 1]).unwrap_or_else(|error| {
            panic!(
                "the first echoed byte must arrive before the peer closes: {error} \
                 (native ring: {native_ring}, port: {port}, local: {local:?}, peer: {peer:?})"
            )
        });
        assert_eq!(
            peeked, 1,
            "the peer must hold an unread echoed byte before closing \
             (native ring: {native_ring}, port: {port}, local: {local:?}, peer: {peer:?})"
        );
        drop(stream);
        let (status, _) = finished(child);
        // `tcp_echo.wf` reports 20 plus the portable class for a refused
        // receive and 30 plus it for a refused send; class 2 is
        // `ConnectionReset` and class 4 is `BrokenPipe`. Which of the
        // three the program observes is the host's own timing and every one of
        // them is the peer's reset reaching source as an ordinary outcome.
        assert!(
            matches!(status, 22 | 32 | 34),
            "a reset must reach source as ConnectionReset or BrokenPipe, got {status} \
             (native ring: {native_ring})"
        );
    }
}

#[cfg(unix)]
#[test]
fn a_whitefoot_client_sends_and_receives_on_both_routes() {
    let llvm = compile_program("tcp_client.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let listener = TcpListener::bind("127.0.0.1:0").expect("listen for the client");
        let port = listener.local_addr().expect("the listening address").port();
        let text = port.to_string();
        let child = program.spawn_on_route(native_ring, &[text.as_bytes()]);
        let mut stream = accept_when_ready(&listener);
        let mut sent = [0_u8; 8];
        stream
            .read_exact(&mut sent)
            .expect("read what the client sent");
        assert_eq!(&sent, b"ABCDEFGH", "native ring: {native_ring}");
        stream.write_all(b"abcdefgh").expect("answer the client");
        // The client reads to the end of its receiving direction, which this
        // peer decides.
        stream.shutdown(Shutdown::Write).expect("stop sending");
        let (status, published) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
        assert_eq!(published, b"abcdefgh", "native ring: {native_ring}");
    }
}

#[cfg(unix)]
#[test]
fn four_connections_reach_one_listener_on_both_routes() {
    let llvm = compile_program("tcp_fanout.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let child = program.spawn_on_route(native_ring, &[b"0"]);
        let port = reported_port(&child);
        for peer in 0..4_u8 {
            let mut stream = connect_when_ready(port);
            let sent = [peer, peer + 1, peer + 2];
            stream.write_all(&sent).expect("send this peer's bytes");
            let mut returned = Vec::new();
            stream
                .read_to_end(&mut returned)
                .expect("read this peer's answer");
            assert_eq!(returned, sent, "peer {peer} (native ring: {native_ring})");
        }
        let (status, _) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
    }
}

#[cfg(unix)]
#[test]
fn the_fanout_loop_has_only_ordinary_counted_permission() {
    // PAR-2 checks the explicit ordinary close/serve statements under its
    // normal conditions. Deleted PAR-3 supplies no second judgment.
    //
    // The serve loop's `close_listener` expression statement is judged by its
    // call's row, exactly as a let-bound call is, so the loop is no longer
    // refused for that spelling. It is refused for what it does. Before
    // v0.77 the reported condition was the `outcome` it carries between
    // iterations; `serve_one` now waits [WAIT-1], and a body holding a waiting
    // call is refused by that condition first [PAR-2].
    let ledger = program_permission_ledger("tcp_fanout.wf");
    assert!(
        ledger.iter().any(|line| line.starts_with("PAR loop")
            && line.contains("denied")
            && line.contains("condition 5:")
            && line.contains("the waiting call serve_one(")),
        "{ledger:?}"
    );
    assert!(
        !ledger
            .iter()
            .any(|line| line.contains("the body contains an expression statement")),
        "{ledger:?}"
    );
    assert!(
        !ledger
            .iter()
            .any(|line| line.starts_with("PAR stage") || line.starts_with("PAR place")),
        "{ledger:?}"
    );
}

/// `tcp_refused.wf` listens on a port the host chooses, reads the address,
/// closes the listener and connects twice to that address: nothing listens
/// there, so the host answers each connect with its own refusal. Both attempts
/// must report ConnectionRefused; failed construction leaves the same factory
/// available for the second ordinary call. The program takes no argument and
/// no port passes through this side.
#[test]
fn two_refused_connects_leave_the_factory_usable_on_both_routes() {
    let llvm = compile_program("tcp_refused.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let child = program.spawn_on_route(native_ring, &[]);
        let (status, _) = finished(child);
        assert_eq!(
            status, 0,
            "native ring: {native_ring}; this is a refusal fixture, not a credit-count assertion"
        );
    }
}

/// Four accepted connections must
/// still be served correctly under --par on native and helper routes, with
/// peers speaking in acceptance order. The earlier reverse-order test was
/// specifically a managed-stack concurrency requirement; this does not claim
/// the same head-of-line-blocking behavior or throughput.
#[cfg(unix)]
#[test]
fn four_peers_are_served_in_order_under_par_on_both_routes() {
    let llvm = compile_program_with_overlap("tcp_fanout.wf");
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let child =
            program.spawn_on_route_with(native_ring, &[("WF_WORKERS", "3")], &[b"0"]);
        let port = reported_port(&child);
        let mut streams = (0..4_u8)
            .map(|_| connect_when_ready(port))
            .collect::<Vec<_>>();
        for peer in 0..4_u8 {
            let stream = &mut streams[usize::from(peer)];
            stream
                .set_read_timeout(Some(Duration::from_secs(20)))
                .expect("bound the wait for this peer's answer");
            let sent = [peer, peer + 1, peer + 2];
            stream.write_all(&sent).expect("send this peer's bytes");
            let mut returned = Vec::new();
            stream.read_to_end(&mut returned).unwrap_or_else(|error| {
                panic!(
                    "peer {peer} was not answered in acceptance order \
                     (native ring: {native_ring}): {error}"
                )
            });
            assert_eq!(returned, sent, "peer {peer} (native ring: {native_ring})");
        }
        drop(streams);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
    }
}

/// Each accepted connection is served by a context of its own [WAIT-3], so a
/// peer is answered while every peer accepted before it is still silent.
/// The peers speak in the reverse of their acceptance order: a server that
/// served one connection at a time would wait on the first, silent peer and
/// never answer the last, and the read timeout would fail this case. Both
/// routes are required: with no ring, a context's socket wait is a readiness
/// wait rather than a blocking call on the one thread every context shares.
/// There are more peers than the helper pool has threads, so a runtime that
/// sent those waits to blocking helpers would hold only as many silent peers
/// as it has helpers and fail here too (`WAITS.md`, the readiness route).
/// Windows has no readiness wait, so there a context's socket wait without
/// the completion port is exactly such a helper wait, and only the port's
/// route runs (status board item coord-wfbl-03-41, "only Linux with a ring
/// runs several drivers").
/// [PRE-2] a deadline ends an accept no client answers and a receive the peer
/// never feeds, each only once the clock has reached it and with nothing
/// transferred: a byte sent afterwards arrives whole, and a sleeping context
/// and a bounded receive of the root both end. The program reports the first
/// check that failed as its status.
#[test]
fn a_passed_deadline_ends_a_wait_and_loses_nothing_on_both_routes() {
    let llvm = compile_program("deadlines.wf");
    let program = build_program(&llvm);
    let routes: &[bool] = if cfg!(windows) {
        &[true]
    } else {
        &[true, false]
    };
    for &native_ring in routes {
        let started = Instant::now();
        let child = program.spawn_on_route(native_ring, &[]);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
        // Three deadlines of 50, 50 and 60 milliseconds passed in turn.
        assert!(
            started.elapsed() >= Duration::from_millis(160),
            "native ring: {native_ring}: {:?}",
            started.elapsed()
        );
    }
}

/// One source ends a guarded atomic statement and a receive without a deadline;
/// a fired watch also ends sleep, and fired-before-wait
/// cancels. Never watches transfer normally, and an unfired watch preserves
/// deadline expiry. Timer/work races disarm and join promptly; two cancellation
/// states order an ordinary Instant target acquired after the guard targets.
/// Silent peers stay open, so EOF cannot satisfy the case.
#[test]
fn cancellation_ends_waits_without_losing_bytes_on_both_routes() {
    let program = build_program(&compile_program("cancellation.wf"));
    for native_ring in [true, false] {
        let child = program.spawn_on_route_with(native_ring, &[("WF_DRIVERS", "1")], &[]);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
    }
}

#[test]
fn every_connection_is_served_in_its_own_context_on_both_routes() {
    const PEERS: u8 = 12;
    let llvm = compile_program("tcp_contexts.wf");
    assert!(
        llvm.contains("@wf__context_launch("),
        "the accept loop starts contexts"
    );
    let program = build_program(&llvm);
    let routes: &[bool] = if cfg!(windows) {
        &[true]
    } else {
        &[true, false]
    };
    for &native_ring in routes {
        let count = PEERS.to_string();
        let child = program.spawn_on_route(native_ring, &[b"0", count.as_bytes()]);
        let port = reported_port(&child);
        let mut streams = (0..PEERS)
            .map(|_| connect_when_ready(port))
            .collect::<Vec<_>>();
        for peer in (0..PEERS).rev() {
            let stream = &mut streams[usize::from(peer)];
            stream
                .set_read_timeout(Some(Duration::from_secs(20)))
                .expect("bound the wait for this peer's answer");
            let sent = [peer, peer + 1, peer + 2];
            stream.write_all(&sent).expect("send this peer's bytes");
            stream
                .shutdown(std::net::Shutdown::Write)
                .expect("finish this peer's sending");
            let mut returned = Vec::new();
            stream.read_to_end(&mut returned).unwrap_or_else(|error| {
                panic!(
                    "peer {peer} was not answered while earlier peers were silent \
                     (native ring: {native_ring}): {error}"
                )
            });
            assert_eq!(returned, sent, "peer {peer} (native ring: {native_ring})");
        }
        drop(streams);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "native ring: {native_ring}");
    }
}

/// Contexts run on several driver threads where the host has a ring, each
/// driver with a ring of its own: with four drivers pinned, 64 peers that all
/// speak at once are each answered, and the server exits zero once every one
/// has closed, which it does only when every context, on whichever driver it
/// ran, has finished before the entry leaves. The last context's finish and
/// the entry's exit happen on different threads, so the case runs several
/// rounds. A host whose kernel refuses the ring runs one driver, and the case
/// then checks only the answers and the exit.
#[cfg(target_os = "linux")]
#[test]
fn contexts_on_four_drivers_serve_every_peer_and_finish_before_the_entry() {
    const PEERS: usize = 64;
    let program = build_program(&compile_program("tcp_contexts.wf"));
    for round in 0..6 {
        let count = PEERS.to_string();
        let child = program.spawn_on_route_with(
            true,
            &[("WF_DRIVERS", "4")],
            &[b"0", count.as_bytes()],
        );
        let port = reported_port(&child);
        let mut streams = (0..PEERS)
            .map(|_| connect_when_ready(port))
            .collect::<Vec<_>>();
        for (peer, stream) in streams.iter_mut().enumerate() {
            let sent = [round as u8, peer as u8, 7];
            stream.write_all(&sent).expect("send this peer's bytes");
        }
        for (peer, stream) in streams.iter_mut().enumerate() {
            stream
                .set_read_timeout(Some(Duration::from_secs(20)))
                .expect("bound the wait for this peer's answer");
            let mut returned = [0_u8; 3];
            stream
                .read_exact(&mut returned)
                .unwrap_or_else(|error| panic!("peer {peer} of round {round}: {error}"));
            assert_eq!(
                returned,
                [round as u8, peer as u8, 7],
                "peer {peer} of round {round}"
            );
        }
        let rings = std::fs::read_dir(format!("/proc/{}/fd", child.id()))
            .expect("list the server's descriptors")
            .filter_map(|entry| std::fs::read_link(entry.ok()?.path()).ok())
            .filter(|target| target.to_string_lossy().contains("io_uring"))
            .count();
        assert!(
            rings == 0 || rings == 4,
            "a server that has a ring runs four drivers with one ring each, \
             and this one holds {rings} rings (round {round})"
        );
        drop(streams);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "round {round}");
    }
}

/// Two bound spawned fetches proceed together [WAIT-3]: the first server
/// answers only once the second has received its request, which a program
/// that waited for the first fetch's byte before sending the second request
/// never sends. Each result is joined where it is first used, the sum.
#[test]
fn two_bound_fetches_proceed_together_on_both_routes() {
    let llvm = compile_program("tcp_gather.wf");
    assert!(
        llvm.contains("@wf__context_launch("),
        "each spawned fetch starts a context"
    );
    let program = build_program(&llvm);
    for native_ring in [true, false] {
        let first = TcpListener::bind("127.0.0.1:0").expect("the first server's port");
        let second = TcpListener::bind("127.0.0.1:0").expect("the second server's port");
        let first_port = first
            .local_addr()
            .expect("first address")
            .port()
            .to_string();
        let second_port = second
            .local_addr()
            .expect("second address")
            .port()
            .to_string();
        let (arrived, second_request) = std::sync::mpsc::channel();
        let second_server = std::thread::spawn(move || {
            let mut stream = accept_when_ready(&second);
            let mut request = [0_u8; 1];
            stream.read_exact(&mut request).expect("the second request");
            arrived.send(request[0]).expect("tell the first server");
            stream.write_all(&[20]).expect("the second answer");
        });
        let first_server = std::thread::spawn(move || {
            let mut stream = accept_when_ready(&first);
            let mut request = [0_u8; 1];
            stream.read_exact(&mut request).expect("the first request");
            let other = second_request
                .recv_timeout(Duration::from_secs(20))
                .expect("the second request arrived while the first fetch waited");
            stream.write_all(&[10]).expect("the first answer");
            (request[0], other)
        });
        let child = program.spawn_on_route(
            native_ring,
            &[first_port.as_bytes(), second_port.as_bytes()],
        );
        let (status, _) = finished(child);
        assert_eq!(
            first_server.join().expect("the first server"),
            (1, 2),
            "native ring: {native_ring}"
        );
        second_server.join().expect("the second server");
        assert_eq!(status, 30, "native ring: {native_ring}");
    }
}

/// Ordinary PAR-2 body-shape rules leave this fanout loop sequential; no
/// suspension classification decides which calls may be handed out.
#[cfg(unix)]
#[test]
fn the_fanout_loop_keeps_denied_calls_on_the_current_stack() {
    let overlapped = compile_program_with_overlap("tcp_fanout.wf");
    let main = emitted_function(&overlapped, "main");
    assert!(main.contains("@wf_serve_one("));
    assert!(!main.contains("@wf__par_publish("));
    assert!(!main.contains("par.staged."));

    let sequential = compile_program_without_overlap("tcp_fanout.wf");
    for entry in [
        "@wf__par_acquire_lane",
        "@wf__par_publish",
        "@wf__par_join",
        "@wf__par_release",
    ] {
        assert!(
            !sequential.contains(entry),
            "the --no-overlap module must name no lane entry, found {entry}"
        );
    }
}

// Reconstruct two ordinary structs from unrelated halves, then close each
// in a different order. The surviving cross must still exchange its bytes.
//
// Ported to v0.60: the unique-reference marker `&uniq` went with [OWN-2], the
// `region` blocks with [OWN-3] and [FORM-8], and `fixed_vector`, `slice_of`
// and `mut_slice_of` with [OP-1]'s retired rows. The one-byte scratch is now
// an inline `Slots<u8, 1>` reached through a range reference [TYPE-9, REF-4],
// a reference parameter is handed on as itself, and each effect occurrence is
// its own `writes` entry [EFF-1]. The exchange, the four close orders and
// every status code the test reads are unchanged.
#[cfg(unix)]
const CROSSED_CONNECTIONS: &str = r#"fn cross(first: std::net::TcpConnection, second: std::net::TcpConnection) -> (a: std::net::TcpConnection, b: std::net::TcpConnection) pure {
  let std::net::TcpConnection(receive: first_receive, send: first_send) = move first;
  let std::net::TcpConnection(receive: second_receive, send: second_send) = move second;
  let a = std::net::TcpConnection(receive: move first_receive, send: move second_send);
  let b = std::net::TcpConnection(receive: move second_receive, send: move first_send);
  return move a, move b;
}

fn close_pair(factory: &std::io::HandleFactory, connection: std::net::TcpConnection, receive_first: Bool) -> result: u8 writes(factory) waits {
  let std::net::TcpConnection(receive: receive, send: send) = move connection;
  let failed = 0_u8;
  if receive_first {
    match std::net::close_receive(factory: factory, receive: move receive) {
      Ok(value: done) => {
      }
      Err(error: problem) => {
        set failed = 1_u8;
      }
    }
    match std::net::close_send(factory: factory, send: move send) {
      Ok(value: done) => {
      }
      Err(error: problem) => {
        set failed = 2_u8;
      }
    }
  } else {
    match std::net::close_send(factory: factory, send: move send) {
      Ok(value: done) => {
      }
      Err(error: problem) => {
        set failed = 3_u8;
      }
    }
    match std::net::close_receive(factory: factory, receive: move receive) {
      Ok(value: done) => {
      }
      Err(error: problem) => {
        set failed = 4_u8;
      }
    }
  }
  return failed;
}

fn remaining(connection: &std::net::TcpConnection) -> result: u8 writes(connection.receive), writes(connection.send) waits {
  let bytes = slots_new::<u8, 1>();
  place_back(window: &bytes, value: 0_u8);
  let destination = &bytes[0_u64..1_u64];
  let no_deadline = None<std::time::Instant>();
  let wait_cancel_1 = std::time::cancel_never();
  let wait_outcome_1 = std::net::receive_next(receive: &connection^.receive, destination: destination, start: 0_u64, end: 1_u64, deadline: no_deadline, cancel: &wait_cancel_1);
  std::time::close_cancel_watch(watch: move wait_cancel_1);
  match wait_outcome_1 {
    Ok(value: received) => {
      if received != 1_u64 {
        return 11_u8;
      }
    }
    Err(error: problem) => {
      return 12_u8;
    }
  }
  if bytes[0_u64] != 66_u8 {
    return 13_u8;
  }
  set bytes[0_u64] = 65_u8;
  let source = &bytes[0_u64..1_u64];
  let wait_cancel_2 = std::time::cancel_never();
  let wait_outcome_2 = std::net::send_once(send: &connection^.send, source: source, start: 0_u64, end: 1_u64, deadline: no_deadline, cancel: &wait_cancel_2);
  std::time::close_cancel_watch(watch: move wait_cancel_2);
  match wait_outcome_2 {
    Ok(value: sent) => {
      if sent != 1_u64 {
        return 14_u8;
      }
    }
    Err(error: problem) => {
      return 15_u8;
    }
  }
  return 0_u8;
}

fn exercise(factory: &std::io::HandleFactory, address: &std::net::SocketAddress) -> result: u8 reads(address), writes(factory) waits {
  let receive_first = True();
  let send_first = False();
  let no_deadline = None<std::time::Instant>();
  let wait_cancel_3 = std::time::cancel_never();
  let wait_outcome_3 = std::net::tcp_connect(factory: factory, address: address, deadline: no_deadline, cancel: &wait_cancel_3);
  std::time::close_cancel_watch(watch: move wait_cancel_3);
  match move wait_outcome_3 {
    Ok(value: first) => {
      let wait_cancel_4 = std::time::cancel_never();
      let wait_outcome_4 = std::net::tcp_connect(factory: factory, address: address, deadline: no_deadline, cancel: &wait_cancel_4);
      std::time::close_cancel_watch(watch: move wait_cancel_4);
      match move wait_outcome_4 {
        Ok(value: second) => {
          let (a, b) = cross(first: move first, second: move second);
          let first_status = close_pair(factory: factory, connection: move a, receive_first: receive_first);
          let exchange_status = remaining(connection: &b);
          let second_status = close_pair(factory: factory, connection: move b, receive_first: send_first);
          if first_status != 0_u8 {
            return 21_u8;
          }
          if second_status != 0_u8 {
            return 22_u8;
          }
          if exchange_status != 0_u8 {
            return exchange_status;
          }
          let wait_cancel_5 = std::time::cancel_never();
          let wait_outcome_5 = std::net::tcp_connect(factory: factory, address: address, deadline: no_deadline, cancel: &wait_cancel_5);
          std::time::close_cancel_watch(watch: move wait_cancel_5);
          match move wait_outcome_5 {
            Ok(value: checkpoint) => {
              let checkpoint_status = remaining(connection: &checkpoint);
              let closed = close_pair(factory: factory, connection: move checkpoint, receive_first: receive_first);
              if closed != 0_u8 {
                return 25_u8;
              }
              return checkpoint_status;
            }
            Err(error: problem) => {
              return 26_u8;
            }
          }
        }
        Err(error: problem) => {
          close_pair(factory: factory, connection: move first, receive_first: receive_first);
          return 23_u8;
        }
      }
    }
    Err(error: problem) => {
      return 24_u8;
    }
  }
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(args: args, drivers: unused_driver_count, cwd: cwd_directory, stdout: out, stderr: err, handles: handles, stdin: input, clock: unused_clock, wall_clock: unused_wall_clock, stops: unused_stops, memory_meter: unused_memory_meter, host_paths: unused_host_paths, process_id: unused_process_id, exit: unused_exit) = move inputs;
  let std::fs::Directory(read: cwd, write: cwd_write) = move cwd_directory;
  std::fs::close_directory_write(factory: &handles, directory: move cwd_write);
  let address = std::net::socket_address_v4(a: 127_u8, b: 0_u8, c: 0_u8, d: 1_u8, port: 49151_u16);
  std::fs::close_directory(factory: &handles, directory: move cwd);
  let outcome = exercise(factory: &handles, address: &address);
  return std::process::exit_status(code: outcome);
}
"#;

#[cfg(unix)]
#[test]
fn crossed_ordinary_tcp_halves_keep_the_other_directions_live() {
    for overlap in [None, Some(OverlapLowering::Off), Some(OverlapLowering::On)] {
        let listener =
            TcpListener::bind("127.0.0.1:0").expect("listen for both ordinary connections");
        listener
            .set_nonblocking(true)
            .expect("bound the wait for both connections");
        let port = listener.local_addr().expect("the listener address").port();
        let source = CROSSED_CONNECTIONS.replace("49151_u16", &format!("{port}_u16"));
        let inputs = [SourceInput::new("crossed.wf", source.as_bytes())];
        let llvm = match overlap {
            None => whitefoot::compile(&inputs, CompilerLimits::default()),
            Some(overlap) => {
                whitefoot::compile_with_overlap(&inputs, CompilerLimits::default(), overlap)
            }
        }
        .expect("ordinary construction and cleanup of crossed halves must compile");
        let program = build_program(&crate::support::sanitized(llvm));
        for native_ring in [true, false] {
            let mut child = program.spawn_on_route(native_ring, &[]);
            let mut accept = || {
                let deadline = Instant::now() + Duration::from_secs(20);
                loop {
                    match listener.accept() {
                        Ok((stream, _)) => {
                            stream
                                .set_nonblocking(false)
                                .expect("read accepted sockets in blocking mode");
                            stream
                                .set_read_timeout(Some(Duration::from_secs(20)))
                                .expect("bound peer reads");
                            stream
                                .set_write_timeout(Some(Duration::from_secs(20)))
                                .expect("bound peer writes");
                            break stream;
                        }
                        Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
                            assert!(Instant::now() < deadline, "connection did not arrive");
                            assert!(
                                child.try_wait().expect("check the child").is_none(),
                                "the program exited before connecting"
                            );
                            std::thread::sleep(Duration::from_millis(10));
                        }
                        Err(error) => panic!("accept an ordinary connection: {error}"),
                    }
                }
            };
            let mut first = accept();
            let mut second = accept();
            // The first crossed struct is gone before WF reads this byte from
            // the second connection and sends 'A' on the first. Closing a
            // crossed struct as one original socket would break this exchange.
            second
                .write_all(b"B")
                .expect("send to the surviving receive half");
            // WF opens this checkpoint only after both crossed pairs close.
            // It must wait here for another B before it can exit, so teardown
            // cannot stand in for the two EOF observations below.
            let mut checkpoint = accept();
            let mut first_bytes = Vec::new();
            first
                .read_to_end(&mut first_bytes)
                .expect("read the surviving send half through its close");
            let mut second_bytes = Vec::new();
            second
                .read_to_end(&mut second_bytes)
                .expect("observe the other send half's close");
            assert_eq!(first_bytes, b"A", "{overlap:?}, native ring {native_ring}");
            assert!(second_bytes.is_empty());
            checkpoint
                .write_all(b"B")
                .expect("release the post-close checkpoint");
            let mut checkpoint_bytes = Vec::new();
            checkpoint
                .read_to_end(&mut checkpoint_bytes)
                .expect("read the checkpoint exchange");
            assert_eq!(checkpoint_bytes, b"A");
            let output = child
                .wait_with_output()
                .expect("wait for the crossed-half program");
            assert!(
                output.status.success(),
                "{overlap:?}, {native_ring}: {output:?}"
            );
            assert!(output.stdout.is_empty());
            assert!(output.stderr.is_empty());
        }
    }
}

/// One RESP2 request of bulk strings.
#[cfg(target_os = "linux")]
fn resp(arguments: &[&str]) -> Vec<u8> {
    let mut bytes = format!("*{}\r\n", arguments.len()).into_bytes();
    for argument in arguments {
        bytes.extend_from_slice(format!("${}\r\n{argument}\r\n", argument.len()).as_bytes());
    }
    bytes
}

/// firn, the Redis-compatible server in `apps/firn`, built once for every
/// case that runs it; each case names its own append-only file, so the shared
/// working directory holds no state one case leaves for another.
#[cfg(target_os = "linux")]
fn firn() -> &'static CompiledProgram {
    static PROGRAM: std::sync::OnceLock<CompiledProgram> = std::sync::OnceLock::new();
    PROGRAM.get_or_init(|| build_app("firn", "firn"))
}

/// Reads one reply line through its CR LF.
#[cfg(target_os = "linux")]
fn reply_line(stream: &mut TcpStream, what: &str) -> String {
    let mut byte = [0_u8; 1];
    let mut line = Vec::new();
    while !line.ends_with(b"\r\n") {
        stream
            .read_exact(&mut byte)
            .unwrap_or_else(|error| panic!("{what}: {error}"));
        line.push(byte[0]);
    }
    String::from_utf8_lossy(&line).into_owned()
}

/// Reads one RESP integer reply.
#[cfg(target_os = "linux")]
fn integer_reply(stream: &mut TcpStream, what: &str) -> i64 {
    let line = reply_line(stream, what);
    line.strip_prefix(':')
        .and_then(|rest| rest.strip_suffix("\r\n"))
        .and_then(|digits| digits.parse().ok())
        .unwrap_or_else(|| panic!("{what}: not an integer reply: {line:?}"))
}

/// Reads one RESP bulk string reply whole.
#[cfg(target_os = "linux")]
fn bulk_reply(stream: &mut TcpStream, what: &str) -> String {
    let header = reply_line(stream, what);
    let length = header
        .strip_prefix('$')
        .and_then(|rest| rest.strip_suffix("\r\n"))
        .and_then(|digits| digits.parse::<usize>().ok())
        .unwrap_or_else(|| panic!("{what}: not a bulk string reply: {header:?}"));
    let mut body = vec![0_u8; length + 2];
    stream
        .read_exact(&mut body)
        .unwrap_or_else(|error| panic!("{what}: {error}"));
    assert!(body.ends_with(b"\r\n"), "{what}: {body:?}");
    body.truncate(length);
    String::from_utf8(body).unwrap_or_else(|error| panic!("{what}: {error}"))
}

/// The section names of an INFO reply in order, checking Redis's form: each
/// section a `# ` header and `name:value` lines, every line ending in CR LF
/// and holding no other CR or LF, one blank line between two sections.
#[cfg(target_os = "linux")]
fn info_sections(info: &str, what: &str) -> Vec<String> {
    assert!(
        info.is_empty() || info.ends_with("\r\n"),
        "{what}: {info:?}"
    );
    info.split("\r\n\r\n")
        .filter(|section| !section.is_empty())
        .map(|section| {
            let body = section.strip_suffix("\r\n").unwrap_or(section);
            let mut lines = body.split("\r\n");
            let header = lines.next().unwrap_or_default();
            assert!(header.starts_with("# "), "{what}: {section:?}");
            assert!(!header.contains(['\r', '\n']), "{what}: {header:?}");
            for line in lines {
                let named = line
                    .split_once(':')
                    .is_some_and(|(name, _)| !name.is_empty());
                assert!(named && !line.contains(['\r', '\n']), "{what}: {line:?}");
            }
            header[2..].to_owned()
        })
        .collect()
}

/// The value of one field of an INFO reply.
#[cfg(target_os = "linux")]
fn info_field(info: &str, name: &str) -> Option<String> {
    info.split("\r\n")
        .find_map(|line| line.strip_prefix(&format!("{name}:")).map(str::to_owned))
}

/// Reads one `TIME` reply as calendar milliseconds.
#[cfg(target_os = "linux")]
fn time_reply(stream: &mut TcpStream, what: &str) -> u64 {
    assert_eq!(reply_line(stream, what), "*2\r\n", "{what}: TIME");
    let mut parts = [0_u64; 2];
    for part in &mut parts {
        reply_line(stream, what);
        let digits = reply_line(stream, what);
        *part = digits
            .trim_end()
            .parse()
            .unwrap_or_else(|_| panic!("{what}: TIME answered {digits:?}"));
    }
    parts[0] * 1000 + parts[1] / 1000
}

/// Reads one whole RESP reply, a bulk string's or an array's elements
/// included, and returns its bytes.
#[cfg(target_os = "linux")]
fn whole_reply(stream: &mut TcpStream, what: &str) -> String {
    let mut reply = reply_line(stream, what);
    let count = reply[1..reply.len() - 2].parse::<i64>().unwrap_or(-1);
    if reply.starts_with('$') && count >= 0 {
        let mut body = vec![0_u8; count as usize + 2];
        stream
            .read_exact(&mut body)
            .unwrap_or_else(|error| panic!("{what}: {error}"));
        reply.push_str(&String::from_utf8_lossy(&body));
    } else if reply.starts_with('*') {
        for _ in 0..count.max(0) {
            reply.push_str(&whole_reply(stream, what));
        }
    }
    reply
}

/// Reads exactly the bytes of the expected replies and compares them.
#[cfg(target_os = "linux")]
fn expect_replies(stream: &mut TcpStream, expected: &[u8], what: &str) {
    let mut returned = vec![0_u8; expected.len()];
    let local = stream.local_addr();
    let peer = stream.peer_addr();
    let mut read = 0;
    while read < returned.len() {
        let error = match retry_interrupted(|| stream.read(&mut returned[read..])) {
            Ok(0) => std::io::Error::new(
                std::io::ErrorKind::UnexpectedEof,
                "peer closed before the expected replies were complete",
            ),
            Ok(count) => {
                read += count;
                continue;
            }
            Err(error) => error,
        };
        panic!(
            "{what}: {error}; expected {} bytes, read {read}; \
             reply prefix (at most 256 bytes): {}; local: {local:?}, peer: {peer:?}",
            expected.len(),
            returned[..read.min(256)].escape_ascii()
        );
    }
    assert_eq!(
        returned.as_slice(),
        expected,
        "{what}; local: {local:?}, peer: {peer:?}"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn reply_assertion_rejects_distinct_non_utf8_bytes() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("listen for the reply regression");
    let address = listener.local_addr().expect("the listener's address");
    let mut stream = connect_to_when_ready(address);
    let (peer, _) = listener.accept().expect("accept the reply regression peer");
    let mut peer = bounded_stream(peer);
    peer.write_all(b"\xff").expect("send the invalid UTF-8 byte");
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        expect_replies(&mut stream, b"\xfe", "different invalid UTF-8 bytes");
    }));
    let failure = outcome.expect_err(
        "different bytes must fail even when their lossy UTF-8 renderings are equal",
    );
    let message = failure
        .downcast_ref::<String>()
        .expect("the byte comparison reports a formatted assertion failure");
    assert!(
        message.contains("assertion `left == right` failed")
            && message.contains("different invalid UTF-8 bytes"),
        "the byte comparison, not a socket error, must fail: {message}"
    );
}

/// [SHARE-1, SHARE-3] firn serves every client over one
/// keyspace: the commands answer as Redis does, a pipelined batch and a
/// command split across two sends are answered whole, and clients that
/// increment one key from four drivers at once lose no increment, which a
/// keyspace not held alone by each atomic statement would.
#[cfg(target_os = "linux")]
#[test]
fn firn_serves_every_client_over_one_keyspace() {
    const CLIENTS: usize = 8;
    const INCREMENTS: usize = 250;
    let program = firn();
    let count = (CLIENTS + 1).to_string();
    let child = program.spawn_on_route_with(
        true,
        &[("WF_DRIVERS", "4")],
        &[b"0", count.as_bytes()],
    );
    let port = reported_port(&child);
    let mut first = connect_when_ready(port);
    first
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the first client's waits");
    let mut batch = Vec::new();
    for request in [
        vec!["PING"],
        vec!["SET", "fruit", "apple"],
        vec!["GET", "fruit"],
        vec!["GET", "absent"],
        vec!["INCR", "fruit"],
        vec!["DEL", "fruit"],
        vec!["DEL", "fruit"],
        vec!["INCR", "total"],
        vec!["CONFIG", "GET", "save"],
    ] {
        batch.extend(resp(&request));
    }
    first.write_all(&batch).expect("send a pipelined batch");
    expect_replies(
        &mut first,
        b"+PONG\r\n+OK\r\n$5\r\napple\r\n$-1\r\n-ERR value is not an integer or out of range\r\n:1\r\n:0\r\n:1\r\n*2\r\n$4\r\nsave\r\n$0\r\n\r\n",
        "the pipelined batch",
    );
    let split = resp(&["SET", "split", "across two sends"]);
    let (head, tail) = split.split_at(11);
    first.write_all(head).expect("send the first part");
    first.flush().expect("flush the first part");
    std::thread::sleep(Duration::from_millis(50));
    first.write_all(tail).expect("send the rest");
    first
        .write_all(&resp(&["GET", "split"]))
        .expect("read it back");
    expect_replies(
        &mut first,
        b"+OK\r\n$16\r\nacross two sends\r\n",
        "a command split across two sends",
    );
    let clients = (0..CLIENTS)
        .map(|client| {
            let mut stream = connect_when_ready(port);
            std::thread::spawn(move || {
                stream
                    .set_read_timeout(Some(Duration::from_secs(20)))
                    .expect("bound this client's waits");
                for _ in 0..INCREMENTS {
                    stream
                        .write_all(&resp(&["INCR", "hits"]))
                        .expect("send an increment");
                    let mut reply = [0_u8; 1];
                    let mut line = Vec::new();
                    loop {
                        stream
                            .read_exact(&mut reply)
                            .unwrap_or_else(|error| panic!("client {client}: {error}"));
                        line.push(reply[0]);
                        if line.ends_with(b"\r\n") {
                            break;
                        }
                    }
                    assert_eq!(line[0], b':', "client {client}: {line:?}");
                }
            })
        })
        .collect::<Vec<_>>();
    for client in clients {
        client.join().expect("a client finished");
    }
    let total = CLIENTS * INCREMENTS;
    first
        .write_all(&resp(&["GET", "hits"]))
        .expect("read the counter");
    expect_replies(
        &mut first,
        format!("${}\r\n{total}\r\n", total.to_string().len()).as_bytes(),
        "every increment",
    );
    drop(first);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// [PRE-2] firn expires keys as Redis does. In one pipelined
/// batch, whose commands all see one reading of the clocks, `TTL` answers -1
/// for a key without an expiry and -2 for an absent one, `EXPIRE` gives one,
/// `PERSIST` removes it once, and `SET` refuses a zero expiry, an unknown
/// option and a count that is not a number. An expiry of 10^11 seconds, past
/// what nanoseconds in 64 bits hold, is kept to the second, as Redis keeps
/// expiries in calendar milliseconds; a negative `EXPIRE` removes the key at
/// once, so that `DBSIZE` no longer counts it, and
/// one whose milliseconds leave the range of i64, alone or added to the time,
/// is refused, also when they would wrap to a small number. `EXPIRE` takes NX,
/// XX, GT and LT as Redis 7.0.15 does, a key without an expiry failing GT and
/// passing LT, refuses NX beside another option and GT beside LT, and echoes
/// an unknown option up to a zero byte, its trailing line ends dropped and any
/// others written as spaces; `EXPIREAT` and `PEXPIREAT` set calendar times
/// that `EXPIRETIME`, rounded to the second as Redis rounds it, and
/// `PEXPIRETIME` give back exactly, and a name only sharing their first eight
/// letters is unknown. A key set with `PX 100` answers a
/// positive `PTTL` and is absent 200 milliseconds later. A key read 5
/// milliseconds after its expiry is absent too, which the command's own check
/// answers: the expiring context wakes only every 100 milliseconds, so without
/// that check the value would usually still be returned. A key lives through
/// the millisecond its expiry names, as Redis's `keyIsExpired` keeps it: of
/// keys set to expire at each of a hundred milliseconds from a reading of the
/// clock, each read back at once in a batch whose commands share the reading a
/// `TIME` before and after them reports, those expiring at that reading or
/// later answer their value and the earlier ones nil.
#[cfg(target_os = "linux")]
#[test]
fn firn_expires_keys_on_both_routes() {
    let program = firn();
    for native_ring in [true, false] {
        let what = format!("native ring: {native_ring}");
        let child = program.spawn_on_route(native_ring, &[b"0", b"1"]);
        let port = reported_port(&child);
        let mut client = connect_when_ready(port);
        client
            .set_read_timeout(Some(Duration::from_secs(20)))
            .expect("bound the client's waits");
        let mut batch = Vec::new();
        for request in [
            vec!["SET", "kept", "1"],
            vec!["SET", "brief", "hello", "PX", "100"],
            vec!["TTL", "kept"],
            vec!["TTL", "absent"],
            vec!["EXPIRE", "kept", "100"],
            vec!["TTL", "kept"],
            vec!["PERSIST", "kept"],
            vec!["TTL", "kept"],
            vec!["PERSIST", "kept"],
            vec!["SET", "other", "v", "EX", "0"],
            vec!["SET", "other", "v", "XX", "1"],
            vec!["SET", "other", "v", "PX", "soon"],
            vec!["DBSIZE"],
            vec!["SET", "far", "v", "EX", "100000000000"],
            vec!["TTL", "far"],
            vec!["EXPIRE", "far", "-1"],
            vec!["DBSIZE"],
            vec!["EXPIRE", "absent", "-1"],
            vec!["SET", "other", "v", "EX", "9223372036854776"],
            vec!["SET", "other", "v", "PX", "9223372036854775807"],
            vec!["SET", "other", "v", "EXAT", "9223372036854776"],
            vec!["PEXPIRE", "kept", "9223372036854775000"],
            vec!["EXPIRE", "kept", "18446744073709552"],
            vec!["EXPIRE", "kept", "-18446744073709552"],
            vec!["SET", "e", "v"],
            vec!["EXPIRE", "e", "100", "nx"],
            vec!["EXPIRE", "e", "200", "NX"],
            vec!["EXPIRE", "e", "50", "gt"],
            vec!["EXPIRE", "e", "300", "GT"],
            vec!["TTL", "e"],
            vec!["EXPIRE", "e", "400", "lt"],
            vec!["EXPIRE", "e", "100", "LT"],
            vec!["EXPIRE", "e", "100", "XX"],
            vec!["PERSIST", "e"],
            vec!["EXPIRE", "e", "100", "XX"],
            vec!["EXPIRE", "e", "100", "GT"],
            vec!["EXPIRE", "e", "100", "LT"],
            vec!["EXPIRE", "e", "100", "NX", "GT"],
            vec!["EXPIRE", "e", "100", "GT", "LT"],
            vec!["EXPIRE", "e", "abc", "FOO"],
            vec!["EXPIRE", "e", "100", "\r\nab\nc\r"],
            vec!["EXPIRE", "e", "100", "fo\0o"],
            vec!["EXPIRE", "e", "100", "nx\0garbage"],
            vec!["EXPIREAT", "e", "99999999999"],
            vec!["EXPIRETIME", "e"],
            vec!["PEXPIRETIME", "e"],
            vec!["PEXPIREAT", "e", "99999999999500"],
            vec!["EXPIRETIME", "e"],
            vec!["PEXPIREAT", "e", "99999999999499"],
            vec!["EXPIRETIME", "e"],
            vec!["PEXPIREAT", "e", "99999999999499", "GT"],
            vec!["PEXPIREAT", "e", "99999999999499", "LT"],
            vec!["EXPIRE", "e", "100", "ab\r\n\0x"],
            vec!["EXPIREAT", "e", "9223372036854776"],
            vec!["EXPIRETIME", "kept"],
            vec!["PEXPIRETIME", "absent"],
            vec!["EXPIRE", "e", "-1", "GT"],
            vec!["EXPIRE", "e", "-1", "XX"],
            vec!["EXISTS", "e"],
            vec!["PEXPIRETIMEX", "e"],
            vec!["EXPIRETIMEX", "e"],
        ] {
            batch.extend(resp(&request));
        }
        client.write_all(&batch).expect("send the expiry batch");
        expect_replies(
            &mut client,
            b"+OK\r\n+OK\r\n:-1\r\n:-2\r\n:1\r\n:100\r\n:1\r\n:-1\r\n:0\r\n-ERR invalid expire time in 'set' command\r\n-ERR syntax error\r\n-ERR value is not an integer or out of range\r\n:2\r\n+OK\r\n:100000000000\r\n:1\r\n:2\r\n:0\r\n-ERR invalid expire time in 'set' command\r\n-ERR invalid expire time in 'set' command\r\n-ERR invalid expire time in 'set' command\r\n-ERR invalid expire time in 'pexpire' command\r\n-ERR invalid expire time in 'expire' command\r\n-ERR invalid expire time in 'expire' command\r\n+OK\r\n:1\r\n:0\r\n:0\r\n:1\r\n:300\r\n:0\r\n:1\r\n:1\r\n:1\r\n:0\r\n:0\r\n:1\r\n-ERR NX and XX, GT or LT options at the same time are not compatible\r\n-ERR GT and LT options at the same time are not compatible\r\n-ERR Unsupported option FOO\r\n-ERR Unsupported option   ab c\r\n-ERR Unsupported option fo\r\n:0\r\n:1\r\n:99999999999\r\n:99999999999000\r\n:1\r\n:100000000000\r\n:1\r\n:99999999999\r\n:0\r\n:0\r\n-ERR Unsupported option ab\r\n-ERR invalid expire time in 'expireat' command\r\n:-1\r\n:-2\r\n:0\r\n:1\r\n:0\r\n-ERR unknown command 'PEXPIRETIMEX', with args beginning with: 'e' \r\n-ERR unknown command 'EXPIRETIMEX', with args beginning with: 'e' \r\n",
            &what,
        );
        client
            .write_all(&resp(&["PTTL", "brief"]))
            .expect("ask the time left");
        let left = integer_reply(&mut client, &what);
        assert!((1..=100).contains(&left), "{what}: {left}");
        std::thread::sleep(Duration::from_millis(200));
        let mut after = resp(&["GET", "brief"]);
        after.extend(resp(&["PTTL", "brief"]));
        after.extend(resp(&["DBSIZE"]));
        client.write_all(&after).expect("read the expired key");
        expect_replies(&mut client, b"$-1\r\n:-2\r\n:1\r\n", &what);
        client
            .write_all(&resp(&["SET", "flash", "v", "PX", "1"]))
            .expect("set a key that expires at once");
        expect_replies(&mut client, b"+OK\r\n", &what);
        std::thread::sleep(Duration::from_millis(5));
        client
            .write_all(&resp(&["GET", "flash"]))
            .expect("read it after its expiry");
        expect_replies(&mut client, b"$-1\r\n", &what);
        // A batch the server read in two parts, or later than the hundredth
        // millisecond, cannot place the boundary and is sent again.
        let mut placed = false;
        for _ in 0..10 {
            client.write_all(&resp(&["TIME"])).expect("ask the time");
            let start = time_reply(&mut client, &what);
            let mut edge = resp(&["TIME"]);
            for offset in 0..100_u64 {
                let key = format!("edge:{offset}");
                let at = (start + offset).to_string();
                edge.extend(resp(&["SET", &key, "v", "PXAT", &at]));
                edge.extend(resp(&["GET", &key]));
            }
            edge.extend(resp(&["TIME"]));
            client
                .write_all(&edge)
                .expect("set keys expiring around the time");
            let now = time_reply(&mut client, &what);
            let mut alive = Vec::new();
            for _ in 0..100 {
                assert_eq!(reply_line(&mut client, &what), "+OK\r\n", "{what}");
                let header = reply_line(&mut client, &what);
                let live = header == "$1\r\n";
                if live {
                    assert_eq!(reply_line(&mut client, &what), "v\r\n", "{what}");
                } else {
                    assert_eq!(header, "$-1\r\n", "{what}");
                }
                alive.push(live);
            }
            let later = time_reply(&mut client, &what);
            if later != now || now < start || now >= start + 100 {
                continue;
            }
            let expected = (0..100)
                .map(|offset| start + offset >= now)
                .collect::<Vec<_>>();
            assert_eq!(
                alive, expected,
                "{what}: keys expiring from {start} on, read at {now}"
            );
            placed = true;
            break;
        }
        assert!(
            placed,
            "{what}: no batch was read at one reading within its keys"
        );
        drop(client);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "{what}");
    }
}

/// [PRE-2] firn's expiring context removes keys no command reads:
/// a thousand keys set with `PX 50` leave `DBSIZE`, which reads no key, at
/// zero within three seconds, as do a key `RENAME` moved and one `COPY` made,
/// whose expiries are queued under their new names.
#[cfg(target_os = "linux")]
#[test]
fn firn_removes_expired_keys_no_command_reads_on_both_routes() {
    const KEYS: usize = 1000;
    let program = firn();
    for native_ring in [true, false] {
        let what = format!("native ring: {native_ring}");
        let child = program.spawn_on_route(native_ring, &[b"0", b"1"]);
        let port = reported_port(&child);
        let mut client = connect_when_ready(port);
        client
            .set_read_timeout(Some(Duration::from_secs(20)))
            .expect("bound the client's waits");
        let mut batch = Vec::new();
        for index in 0..KEYS {
            let key = format!("key:{index}");
            batch.extend(resp(&["SET", &key, "v", "PX", "50"]));
        }
        for request in [
            vec!["SET", "mover", "v", "PX", "200"],
            vec!["RENAME", "mover", "moved"],
            vec!["SET", "copier", "v", "PX", "200"],
            vec!["COPY", "copier", "copied"],
        ] {
            batch.extend(resp(&request));
        }
        client.write_all(&batch).expect("send the keys");
        let mut expected = b"+OK\r\n".repeat(KEYS);
        expected.extend_from_slice(b"+OK\r\n+OK\r\n+OK\r\n:1\r\n");
        expect_replies(&mut client, &expected, &what);
        let started = Instant::now();
        loop {
            client
                .write_all(&resp(&["DBSIZE"]))
                .expect("count the keys");
            let size = integer_reply(&mut client, &what);
            if size == 0 {
                break;
            }
            assert!(
                started.elapsed() < Duration::from_secs(3),
                "{what}: {size} keys left"
            );
            std::thread::sleep(Duration::from_millis(50));
        }
        drop(client);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "{what}");
    }
}

/// [PRE-2] firn replays its append-only file after a restart:
/// every change the first run made, set, removed, incremented, given an expiry
/// or made persistent, holds in the second, and a key whose expiry passed
/// while firn was stopped is absent. As in Redis, the replay applies the
/// file's commands in order without expiring anything, so a key made
/// persistent before its expiry holds its value, and a key incremented before
/// its expiry passed is absent rather than counting again from one. A key a
/// command finds expired is removed, and the file records the removal, as
/// Redis propagates it, so that the commands after it replay as they ran: a
/// `SET` with NX, one with KEEPTTL, an `INCR`, `APPEND`, `SETRANGE`, `MSETNX`
/// and `INCRBYFLOAT` on a key set already expired, a `SET` with NX after
/// `EXISTS`, `GET`, `TTL`, `TYPE`, `DEL`, `PERSIST`, `EXPIRE`, a negative
/// `EXPIRE`, `GETDEL`, `GETEX`, `STRLEN`, `GETRANGE`, `MGET`, or `RENAME` or
/// `COPY` from it, found it so, and a `RENAMENX` and a `COPY` onto it hold
/// their values after the restart, the `INCR` counting from zero and KEEPTTL,
/// as `INCRBYFLOAT`'s record has it, keeping no expiry. Each expiry given
/// relative to the time, by `SET` with EX or PX,
/// `SETEX`, `PSETEX`, `GETEX`, `EXPIRE` with an option and `PEXPIRE`, keeps
/// the very calendar millisecond `PEXPIRETIME` gave before the restart, which
/// a file recording the relative amount would replay later; a string
/// `APPEND` and `SETRANGE` edited holds its bytes; an expiry moves with its
/// key under `RENAME` and is copied with it by `COPY`; and a sum `INCRBYFLOAT`
/// wrote keeps its text and the key its expiry. The first run ends once its
/// one client has closed, after its writer appended and synced the last
/// changes.
#[cfg(target_os = "linux")]
#[test]
fn firn_replays_its_append_only_file_after_a_restart_on_both_routes() {
    let program = firn();
    for native_ring in [true, false] {
        let what = format!("native ring: {native_ring}");
        let name = format!("replay-{native_ring}.aof");
        let child = program.spawn_on_route(native_ring, &[b"0", b"1", name.as_bytes()]);
        let port = reported_port(&child);
        let mut client = connect_when_ready(port);
        client
            .set_read_timeout(Some(Duration::from_secs(20)))
            .expect("bound the first client's waits");
        let mut batch = Vec::new();
        for request in [
            vec!["SET", "gone", "v"],
            vec!["SET", "brief", "v", "PX", "300"],
            vec!["SET", "long", "v", "EX", "100"],
            vec!["INCR", "count"],
            vec!["INCR", "count"],
            vec!["INCRBY", "count", "10"],
            vec!["DECRBY", "count", "3"],
            vec!["DECR", "count"],
            vec!["DEL", "gone"],
            vec!["SET", "kept", "v", "PX", "60000"],
            vec!["PERSIST", "kept"],
            vec!["SET", "later", "v", "PX", "60000"],
            vec!["SET", "persisted", "v", "PX", "300"],
            vec!["PERSIST", "persisted"],
            vec!["SET", "bumped", "5", "PX", "300"],
            vec!["INCR", "bumped"],
            vec!["SET", "lazy:a", "old", "PXAT", "1"],
            vec!["SET", "lazy:a", "new", "NX"],
            vec!["SET", "lazy:b", "5", "PXAT", "1"],
            vec!["INCR", "lazy:b"],
            vec!["SET", "lazy:c", "old", "PXAT", "1"],
            vec!["EXISTS", "lazy:c"],
            vec!["SET", "lazy:c", "new", "NX"],
            vec!["SET", "lazy:d", "old", "PXAT", "1"],
            vec!["GET", "lazy:d"],
            vec!["SET", "lazy:d", "new", "NX"],
            vec!["SET", "lazy:e", "old", "PXAT", "1"],
            vec!["SET", "lazy:e", "new", "KEEPTTL"],
            vec!["SET", "lazy:f", "old", "PXAT", "1"],
            vec!["TTL", "lazy:f"],
            vec!["SET", "lazy:f", "new", "NX"],
            vec!["SET", "lazy:g", "old", "PXAT", "1"],
            vec!["TYPE", "lazy:g"],
            vec!["SET", "lazy:g", "new", "NX"],
            vec!["SET", "lazy:h", "old", "PXAT", "1"],
            vec!["DEL", "lazy:h"],
            vec!["SET", "lazy:h", "new", "NX"],
            vec!["SET", "lazy:i", "old", "PXAT", "1"],
            vec!["PERSIST", "lazy:i"],
            vec!["SET", "lazy:i", "new", "NX"],
            vec!["SET", "lazy:j", "old", "PXAT", "1"],
            vec!["EXPIRE", "lazy:j", "100"],
            vec!["SET", "lazy:j", "new", "NX"],
            vec!["SET", "lazy:k", "old", "PXAT", "1"],
            vec!["GETDEL", "lazy:k"],
            vec!["SET", "lazy:k", "new", "NX"],
            vec!["SET", "lazy:l", "old", "PXAT", "1"],
            vec!["GETEX", "lazy:l", "PERSIST"],
            vec!["SET", "lazy:l", "new", "NX"],
            vec!["SET", "lazy:m", "old", "PXAT", "1"],
            vec!["EXPIRE", "lazy:m", "-1"],
            vec!["SET", "lazy:m", "new", "NX"],
            vec!["SET", "lazy:n", "old", "PXAT", "1"],
            vec!["APPEND", "lazy:n", "x"],
            vec!["SET", "lazy:o", "old", "PXAT", "1"],
            vec!["SETRANGE", "lazy:o", "0", "x"],
            vec!["SET", "lazy:p", "old", "PXAT", "1"],
            vec!["STRLEN", "lazy:p"],
            vec!["SET", "lazy:p", "new", "NX"],
            vec!["SET", "lazy:q", "old", "PXAT", "1"],
            vec!["GETRANGE", "lazy:q", "0", "-1"],
            vec!["SET", "lazy:q", "new", "NX"],
            vec!["SET", "lazy:r", "old", "PXAT", "1"],
            vec!["MGET", "lazy:r"],
            vec!["SET", "lazy:r", "new", "NX"],
            vec!["SET", "lazy:s", "old", "PXAT", "1"],
            vec!["MSETNX", "lazy:s", "new"],
            vec!["SET", "lazy:t", "5", "PXAT", "1"],
            vec!["INCRBYFLOAT", "lazy:t", "0.5"],
            vec!["SET", "lazy:u", "old", "PXAT", "1"],
            vec!["RENAME", "lazy:u", "lazy:u2"],
            vec!["SET", "lazy:u", "new", "NX"],
            vec!["SET", "lazy:v", "old", "PXAT", "1"],
            vec!["SET", "lazy:vs", "v"],
            vec!["RENAMENX", "lazy:vs", "lazy:v"],
            vec!["SET", "lazy:w", "old", "PXAT", "1"],
            vec!["COPY", "lazy:w", "lazy:w2"],
            vec!["SET", "lazy:w", "new", "NX"],
            vec!["SET", "lazy:x", "old", "PXAT", "1"],
            vec!["SET", "lazy:xs", "v"],
            vec!["COPY", "lazy:xs", "lazy:x"],
            vec!["SETEX", "at:setex", "100", "v"],
            vec!["PSETEX", "at:psetex", "100000", "v"],
            vec!["SET", "at:getex", "v"],
            vec!["GETEX", "at:getex", "EX", "100"],
            vec!["SET", "at:expire", "v"],
            vec!["EXPIRE", "at:expire", "100", "NX"],
            vec!["SET", "at:pexpire", "v"],
            vec!["PEXPIRE", "at:pexpire", "100000"],
            vec!["SET", "edited", "ab"],
            vec!["APPEND", "edited", "cd"],
            vec!["SETRANGE", "edited", "1", "XY"],
            vec!["MSETNX", "pair:a", "1", "pair:b", "2"],
            vec!["SET", "mv:src", "v", "PXAT", "99999999999999"],
            vec!["RENAME", "mv:src", "mv:dst"],
            vec!["COPY", "mv:dst", "mv:copy"],
            vec!["SET", "float", "10.5", "PXAT", "99999999999999"],
            vec!["INCRBYFLOAT", "float", "0.1"],
        ] {
            batch.extend(resp(&request));
        }
        client.write_all(&batch).expect("send the changes");
        expect_replies(
            &mut client,
            b"+OK\r\n+OK\r\n+OK\r\n:1\r\n:2\r\n:12\r\n:9\r\n:8\r\n:1\r\n+OK\r\n:1\r\n+OK\r\n+OK\r\n:1\r\n+OK\r\n:6\r\n+OK\r\n+OK\r\n+OK\r\n:1\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n$-1\r\n+OK\r\n+OK\r\n+OK\r\n+OK\r\n:-2\r\n+OK\r\n+OK\r\n+none\r\n+OK\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n$-1\r\n+OK\r\n+OK\r\n$-1\r\n+OK\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n:1\r\n+OK\r\n:1\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n$0\r\n\r\n+OK\r\n+OK\r\n*1\r\n$-1\r\n+OK\r\n+OK\r\n:1\r\n+OK\r\n$3\r\n0.5\r\n+OK\r\n-ERR no such key\r\n+OK\r\n+OK\r\n+OK\r\n:1\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n+OK\r\n:1\r\n+OK\r\n+OK\r\n+OK\r\n$1\r\nv\r\n+OK\r\n:1\r\n+OK\r\n:1\r\n+OK\r\n:4\r\n:4\r\n:1\r\n+OK\r\n+OK\r\n:1\r\n+OK\r\n$4\r\n10.6\r\n",
            &what,
        );
        let timed = [
            "long",
            "later",
            "at:setex",
            "at:psetex",
            "at:getex",
            "at:expire",
            "at:pexpire",
        ];
        let mut expiries = Vec::new();
        for key in timed {
            client
                .write_all(&resp(&["PEXPIRETIME", key]))
                .expect("ask the expiry");
            expiries.push(integer_reply(&mut client, &what));
        }
        drop(client);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "{what}: the first run");
        std::thread::sleep(Duration::from_millis(400));
        let child = program.spawn_on_route(native_ring, &[b"0", b"1", name.as_bytes()]);
        let port = reported_port(&child);
        let mut client = connect_when_ready(port);
        client
            .set_read_timeout(Some(Duration::from_secs(20)))
            .expect("bound the second client's waits");
        let mut batch = Vec::new();
        for request in [
            vec!["GET", "gone"],
            vec!["GET", "brief"],
            vec!["GET", "long"],
            vec!["GET", "count"],
            vec!["GET", "kept"],
            vec!["TTL", "kept"],
            vec!["GET", "persisted"],
            vec!["TTL", "persisted"],
            vec!["GET", "bumped"],
            vec!["DBSIZE"],
            vec!["GET", "lazy:a"],
            vec!["GET", "lazy:b"],
            vec!["TTL", "lazy:b"],
            vec!["GET", "lazy:c"],
            vec!["GET", "lazy:d"],
            vec!["GET", "lazy:e"],
            vec!["TTL", "lazy:e"],
            vec!["GET", "lazy:f"],
            vec!["GET", "lazy:g"],
            vec!["GET", "lazy:h"],
            vec!["GET", "lazy:i"],
            vec!["GET", "lazy:j"],
            vec!["GET", "lazy:k"],
            vec!["GET", "lazy:l"],
            vec!["GET", "lazy:m"],
            vec!["GET", "lazy:n"],
            vec!["GET", "lazy:o"],
            vec!["GET", "lazy:p"],
            vec!["GET", "lazy:q"],
            vec!["GET", "lazy:r"],
            vec!["GET", "lazy:s"],
            vec!["GET", "lazy:t"],
            vec!["GET", "lazy:u"],
            vec!["GET", "lazy:v"],
            vec!["GET", "lazy:w"],
            vec!["GET", "lazy:x"],
            vec!["GET", "edited"],
            vec!["MGET", "pair:a", "pair:b"],
            vec!["PEXPIRETIME", "mv:dst"],
            vec!["PEXPIRETIME", "mv:copy"],
            vec!["EXISTS", "mv:src"],
            vec!["GET", "float"],
            vec!["PEXPIRETIME", "float"],
        ] {
            batch.extend(resp(&request));
        }
        client.write_all(&batch).expect("read the replayed keys");
        expect_replies(
            &mut client,
            b"$-1\r\n$-1\r\n$1\r\nv\r\n$1\r\n8\r\n$1\r\nv\r\n:-1\r\n$1\r\nv\r\n:-1\r\n$-1\r\n:41\r\n$3\r\nnew\r\n$1\r\n1\r\n:-1\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n:-1\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n$1\r\nx\r\n$1\r\nx\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\n0.5\r\n$3\r\nnew\r\n$1\r\nv\r\n$3\r\nnew\r\n$1\r\nv\r\n$4\r\naXYd\r\n*2\r\n$1\r\n1\r\n$1\r\n2\r\n:99999999999999\r\n:99999999999999\r\n:0\r\n$4\r\n10.6\r\n:99999999999999\r\n",
            &what,
        );
        for (key, expiry) in timed.iter().zip(&expiries) {
            client
                .write_all(&resp(&["PEXPIRETIME", key]))
                .expect("ask the replayed expiry");
            let replayed = integer_reply(&mut client, &what);
            assert_eq!(replayed, *expiry, "{what}: the expiry of {key}");
        }
        client
            .write_all(&resp(&["TTL", "long"]))
            .expect("ask the time left");
        let long = integer_reply(&mut client, &what);
        assert!((98..=100).contains(&long), "{what}: {long}");
        client
            .write_all(&resp(&["PTTL", "later"]))
            .expect("ask the time left");
        let later = integer_reply(&mut client, &what);
        assert!((58_000..=60_000).contains(&later), "{what}: {later}");
        drop(client);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "{what}: the second run");
    }
}

/// [PRE-2] firn replays list and set changes after a restart on both routes.
/// A list pushed to or moved to and a set added to or moved to after expiry
/// retain their new values. Keys removed on expiry before RPUSH by list pops,
/// updates, removals, trims, inserts or moves, or set removals, pops, moves or
/// stores replay with their new list values. The first run closes after its
/// writer appends and syncs the changes; the second checks their values and
/// the database size alongside seeded string keys.
#[cfg(target_os = "linux")]
#[test]
fn firn_replays_its_append_only_file_after_a_restart_on_both_routes_with_lists_and_sets() {
    let program = firn();
    for native_ring in [true, false] {
        let what = format!("native ring: {native_ring}");
        let name = format!("replay-lists-sets-{native_ring}.aof");
        let child = program.spawn_on_route(native_ring, &[b"0", b"1", name.as_bytes()]);
        let port = reported_port(&child);
        let mut client = connect_when_ready(port);
        client
            .set_read_timeout(Some(Duration::from_secs(20)))
            .expect("bound the first client's waits");
        // The distinct GET count and DBSIZE replies need the base case's 18 live
        // keys, but none of its expiry or lazy-removal operations.
        client
            .write_all(&resp(&[
                "MSET",
                "long",
                "v",
                "count",
                "2",
                "kept",
                "v",
                "later",
                "v",
                "persisted",
                "v",
                "lazy:a",
                "new",
                "lazy:b",
                "1",
                "lazy:c",
                "new",
                "lazy:d",
                "new",
                "lazy:e",
                "new",
                "lazy:f",
                "new",
                "lazy:g",
                "new",
                "lazy:h",
                "new",
                "lazy:i",
                "new",
                "lazy:j",
                "new",
                "lazy:k",
                "new",
                "lazy:l",
                "new",
                "lazy:m",
                "new",
            ]))
            .expect("seed the live string keys");
        expect_replies(&mut client, b"+OK\r\n", &what);
        // Keys a list or set command finds expired: each is given an expiry of one
        // millisecond and written five milliseconds later, by a command that
        // writes it or by one that only removes it, then by RPUSH.
        let mut batch = Vec::new();
        for request in [
            vec!["RPUSH", "list:push", "old"],
            vec!["RPUSH", "list:pop", "old"],
            vec!["RPUSH", "list:set", "old"],
            vec!["RPUSH", "list:rem", "old"],
            vec!["RPUSH", "list:trim", "old"],
            vec!["RPUSH", "list:insert", "old"],
            vec!["RPUSH", "list:from", "old"],
            vec!["RPUSH", "list:to", "old"],
            vec!["RPUSH", "list:source", "m"],
            vec!["SADD", "set:add", "old"],
            vec!["SADD", "set:rem", "old"],
            vec!["SADD", "set:pop", "old"],
            vec!["SADD", "set:from", "old"],
            vec!["SADD", "set:to", "old"],
            vec!["SADD", "set:store", "old"],
            vec!["SADD", "set:moving", "m"],
            vec!["SADD", "set:other", "old"],
        ] {
            batch.extend(resp(&request));
        }
        for key in [
            "list:push",
            "list:pop",
            "list:set",
            "list:rem",
            "list:trim",
            "list:insert",
            "list:from",
            "list:to",
            "set:add",
            "set:rem",
            "set:pop",
            "set:from",
            "set:to",
            "set:store",
        ] {
            batch.extend(resp(&["PEXPIRE", key, "1"]));
        }
        client.write_all(&batch).expect("give keys a brief expiry");
        expect_replies(&mut client, &b":1\r\n".repeat(31), &what);
        std::thread::sleep(Duration::from_millis(5));
        let mut batch = Vec::new();
        for request in [
            vec!["LPUSH", "list:push", "new"],
            vec!["LPOP", "list:pop"],
            vec!["LSET", "list:set", "0", "v"],
            vec!["LREM", "list:rem", "0", "old"],
            vec!["LTRIM", "list:trim", "0", "0"],
            vec!["LINSERT", "list:insert", "BEFORE", "old", "v"],
            vec!["LMOVE", "list:from", "list:nowhere", "LEFT", "LEFT"],
            vec!["LMOVE", "list:source", "list:to", "LEFT", "RIGHT"],
            vec!["SADD", "set:add", "new"],
            vec!["SREM", "set:rem", "old"],
            vec!["SPOP", "set:pop"],
            vec!["SMOVE", "set:from", "set:nowhere", "old"],
            vec!["SMOVE", "set:moving", "set:to", "m"],
            vec!["SINTERSTORE", "set:stored", "set:store", "set:other"],
        ] {
            batch.extend(resp(&request));
        }
        for key in [
            "list:pop",
            "list:set",
            "list:rem",
            "list:trim",
            "list:insert",
            "list:from",
            "set:rem",
            "set:pop",
            "set:from",
            "set:store",
        ] {
            batch.extend(resp(&["RPUSH", key, "new"]));
        }
        client
            .write_all(&batch)
            .expect("write the keys found expired");
        let mut expected = b":1\r\n$-1\r\n-ERR no such key\r\n:0\r\n+OK\r\n:0\r\n$-1\r\n$1\r\nm\r\n:1\r\n:0\r\n$-1\r\n:0\r\n:1\r\n:0\r\n".to_vec();
        expected.extend_from_slice(&b":1\r\n".repeat(10));
        expect_replies(&mut client, &expected, &what);
        drop(client);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "{what}: the first run");
        std::thread::sleep(Duration::from_millis(400));
        let child = program.spawn_on_route(native_ring, &[b"0", b"1", name.as_bytes()]);
        let port = reported_port(&child);
        let mut client = connect_when_ready(port);
        client
            .set_read_timeout(Some(Duration::from_secs(20)))
            .expect("bound the second client's waits");
        let mut batch = Vec::new();
        for request in [vec!["GET", "count"], vec!["DBSIZE"]] {
            batch.extend(resp(&request));
        }
        client
            .write_all(&batch)
            .expect("read the replayed key count");
        expect_replies(&mut client, b"$1\r\n2\r\n:33\r\n", &what);
        let reads = [
            (
                vec!["LRANGE", "list:push", "0", "-1"],
                "*1\r\n$3\r\nnew\r\n",
            ),
            (vec!["LRANGE", "list:pop", "0", "-1"], "*1\r\n$3\r\nnew\r\n"),
            (vec!["LRANGE", "list:set", "0", "-1"], "*1\r\n$3\r\nnew\r\n"),
            (vec!["LRANGE", "list:rem", "0", "-1"], "*1\r\n$3\r\nnew\r\n"),
            (
                vec!["LRANGE", "list:trim", "0", "-1"],
                "*1\r\n$3\r\nnew\r\n",
            ),
            (
                vec!["LRANGE", "list:insert", "0", "-1"],
                "*1\r\n$3\r\nnew\r\n",
            ),
            (
                vec!["LRANGE", "list:from", "0", "-1"],
                "*1\r\n$3\r\nnew\r\n",
            ),
            (vec!["LRANGE", "list:to", "0", "-1"], "*1\r\n$1\r\nm\r\n"),
            (vec!["LRANGE", "set:rem", "0", "-1"], "*1\r\n$3\r\nnew\r\n"),
            (vec!["LRANGE", "set:pop", "0", "-1"], "*1\r\n$3\r\nnew\r\n"),
            (vec!["LRANGE", "set:from", "0", "-1"], "*1\r\n$3\r\nnew\r\n"),
            (
                vec!["LRANGE", "set:store", "0", "-1"],
                "*1\r\n$3\r\nnew\r\n",
            ),
            (vec!["SMEMBERS", "set:add"], "*1\r\n$3\r\nnew\r\n"),
            (vec!["SMEMBERS", "set:to"], "*1\r\n$1\r\nm\r\n"),
        ];
        let mut batch = Vec::new();
        for (request, _) in &reads {
            batch.extend(resp(request));
        }
        client
            .write_all(&batch)
            .expect("read the keys found expired");
        let mut wrong = Vec::new();
        for (request, expected) in &reads {
            let reply = whole_reply(&mut client, &what);
            if reply != *expected {
                wrong.push(format!("{}: {reply:?}", request[1]));
            }
        }
        assert!(
            wrong.is_empty(),
            "{what}: keys replayed against the values that had expired: {wrong:?}"
        );
        drop(client);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "{what}: the second run");
    }
}

/// [PRE-2] firn records its writes in its append-only file as Redis 7.0.15
/// propagates them, which a replay does not show where two forms replay to the
/// same state: a key `MSET` or `GET` finds expired is recorded as its `DEL`
/// before the command, and so is each key `MSETNX` finds expired before its
/// first live one, and each key `DEL` or `EXISTS` finds expired, once, in the
/// order named; `GETDEL` is recorded as `DEL`,
/// `GETSET` as `SET`, `INCRBYFLOAT` as `SET` with `KEEPTTL`, `GETEX` as
/// `PEXPIREAT` or `PERSIST`, `EXAT` as `PXAT` and `EXPIREAT` as `PEXPIREAT`,
/// both in milliseconds, a `PEXPIREAT` its LT refused not at all, and the
/// other commands as they were sent. The expected file is redis-server
/// 7.0.15's for the same requests but for the `SELECT 0` it writes first and
/// the `MULTI` and `EXEC` it brackets one command's records in. The expiring
/// context, which records the same `DEL` when it removes an expired key
/// first, could change the file only by removing `zz` or `aa` between their
/// `SET` and `MSETNX`, a window of microseconds.
#[cfg(target_os = "linux")]
#[test]
fn firn_records_its_writes_as_redis_propagates_them() {
    let program = firn();
    let fixture = fixture_directory();
    let child = program.spawn_in(fixture.path(), true, &[], &[b"0", b"1", b"forms.aof"]);
    let port = reported_port(&child);
    let client = std::thread::spawn(move || {
        let mut client = connect_when_ready(port);
        let mut batch = Vec::new();
        for request in [
            vec!["SET", "mset:k", "old", "PXAT", "1"],
            vec!["MSET", "mset:k", "new"],
            vec!["SET", "read", "v", "PXAT", "1"],
            vec!["GET", "read"],
            vec!["SET", "gd", "v"],
            vec!["GETDEL", "gd"],
            vec!["SET", "gs", "a"],
            vec!["GETSET", "gs", "b"],
            vec!["SET", "f", "10.5"],
            vec!["INCRBYFLOAT", "f", "0.1"],
            vec!["SET", "ge", "v"],
            vec!["GETEX", "ge", "PXAT", "99999999999999"],
            vec!["GETEX", "ge", "PERSIST"],
            vec!["SET", "at", "v", "EXAT", "99999999999"],
            vec!["EXPIREAT", "at", "99999999998"],
            vec!["PEXPIREAT", "at", "99999999999999", "LT"],
            vec!["SETNX", "nx", "v"],
            vec!["APPEND", "ap", "x"],
            vec!["SETRANGE", "ap", "3", "y"],
            vec!["INCRBY", "ib", "5"],
            vec!["DECR", "ib"],
            vec!["SET", "zz", "1", "PXAT", "1"],
            vec!["SET", "aa", "1", "PXAT", "1"],
            vec!["SET", "live", "v"],
            vec!["MSETNX", "zz", "1", "aa", "2", "live", "3"],
            vec!["MSETNX", "m1", "a", "m2", "b"],
            vec!["RENAME", "m1", "m3"],
            vec!["COPY", "m3", "m4"],
            vec!["UNLINK", "m4"],
            vec!["SET", "y2", "1", "PXAT", "1"],
            vec!["SET", "y1", "1", "PXAT", "1"],
            vec!["DEL", "y2", "y1", "y2"],
            vec!["SET", "x2", "1", "PXAT", "1"],
            vec!["SET", "x1", "1", "PXAT", "1"],
            vec!["EXISTS", "x2", "x1"],
        ] {
            batch.extend(resp(&request));
        }
        client.write_all(&batch).expect("send the writes");
        expect_replies(
            &mut client,
            b"+OK\r\n+OK\r\n+OK\r\n$-1\r\n+OK\r\n$1\r\nv\r\n+OK\r\n$1\r\na\r\n+OK\r\n$4\r\n10.6\r\n+OK\r\n$1\r\nv\r\n$1\r\nv\r\n+OK\r\n:1\r\n:0\r\n:1\r\n:1\r\n:4\r\n:5\r\n:4\r\n+OK\r\n+OK\r\n+OK\r\n:0\r\n:1\r\n+OK\r\n:1\r\n:1\r\n+OK\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n:0\r\n",
            "the writes",
        );
    });
    client.join().expect("the client's exchange");
    let (status, _) = finished(child);
    assert_eq!(status, 0, "firn");
    let file = std::fs::read(fixture.path().join("forms.aof")).expect("read firn's file");
    assert_eq!(
        String::from_utf8_lossy(&file),
        String::from_utf8_lossy(
            b"*5\r\n$3\r\nSET\r\n$6\r\nmset:k\r\n$3\r\nold\r\n$4\r\nPXAT\r\n$1\r\n1\r\n*2\r\n$3\r\nDEL\r\n$6\r\nmset:k\r\n*3\r\n$4\r\nMSET\r\n$6\r\nmset:k\r\n$3\r\nnew\r\n*5\r\n$3\r\nSET\r\n$4\r\nread\r\n$1\r\nv\r\n$4\r\nPXAT\r\n$1\r\n1\r\n*2\r\n$3\r\nDEL\r\n$4\r\nread\r\n*3\r\n$3\r\nSET\r\n$2\r\ngd\r\n$1\r\nv\r\n*2\r\n$3\r\nDEL\r\n$2\r\ngd\r\n*3\r\n$3\r\nSET\r\n$2\r\ngs\r\n$1\r\na\r\n*3\r\n$3\r\nSET\r\n$2\r\ngs\r\n$1\r\nb\r\n*3\r\n$3\r\nSET\r\n$1\r\nf\r\n$4\r\n10.5\r\n*4\r\n$3\r\nSET\r\n$1\r\nf\r\n$4\r\n10.6\r\n$7\r\nKEEPTTL\r\n*3\r\n$3\r\nSET\r\n$2\r\nge\r\n$1\r\nv\r\n*3\r\n$9\r\nPEXPIREAT\r\n$2\r\nge\r\n$14\r\n99999999999999\r\n*2\r\n$7\r\nPERSIST\r\n$2\r\nge\r\n*5\r\n$3\r\nSET\r\n$2\r\nat\r\n$1\r\nv\r\n$4\r\nPXAT\r\n$14\r\n99999999999000\r\n*3\r\n$9\r\nPEXPIREAT\r\n$2\r\nat\r\n$14\r\n99999999998000\r\n*3\r\n$5\r\nSETNX\r\n$2\r\nnx\r\n$1\r\nv\r\n*3\r\n$6\r\nAPPEND\r\n$2\r\nap\r\n$1\r\nx\r\n*4\r\n$8\r\nSETRANGE\r\n$2\r\nap\r\n$1\r\n3\r\n$1\r\ny\r\n*3\r\n$6\r\nINCRBY\r\n$2\r\nib\r\n$1\r\n5\r\n*2\r\n$4\r\nDECR\r\n$2\r\nib\r\n*5\r\n$3\r\nSET\r\n$2\r\nzz\r\n$1\r\n1\r\n$4\r\nPXAT\r\n$1\r\n1\r\n*5\r\n$3\r\nSET\r\n$2\r\naa\r\n$1\r\n1\r\n$4\r\nPXAT\r\n$1\r\n1\r\n*3\r\n$3\r\nSET\r\n$4\r\nlive\r\n$1\r\nv\r\n*2\r\n$3\r\nDEL\r\n$2\r\nzz\r\n*2\r\n$3\r\nDEL\r\n$2\r\naa\r\n*5\r\n$6\r\nMSETNX\r\n$2\r\nm1\r\n$1\r\na\r\n$2\r\nm2\r\n$1\r\nb\r\n*3\r\n$6\r\nRENAME\r\n$2\r\nm1\r\n$2\r\nm3\r\n*3\r\n$4\r\nCOPY\r\n$2\r\nm3\r\n$2\r\nm4\r\n*2\r\n$6\r\nUNLINK\r\n$2\r\nm4\r\n*5\r\n$3\r\nSET\r\n$2\r\ny2\r\n$1\r\n1\r\n$4\r\nPXAT\r\n$1\r\n1\r\n*5\r\n$3\r\nSET\r\n$2\r\ny1\r\n$1\r\n1\r\n$4\r\nPXAT\r\n$1\r\n1\r\n*2\r\n$3\r\nDEL\r\n$2\r\ny2\r\n*2\r\n$3\r\nDEL\r\n$2\r\ny1\r\n*5\r\n$3\r\nSET\r\n$2\r\nx2\r\n$1\r\n1\r\n$4\r\nPXAT\r\n$1\r\n1\r\n*5\r\n$3\r\nSET\r\n$2\r\nx1\r\n$1\r\n1\r\n$4\r\nPXAT\r\n$1\r\n1\r\n*2\r\n$3\r\nDEL\r\n$2\r\nx2\r\n*2\r\n$3\r\nDEL\r\n$2\r\nx1\r\n"
        ),
        "firn's append-only file"
    );
}

/// [PRE-2] a deadline on `receive_next` closes a client silent past
/// firn's idle limit: with a limit of one second, the connection ends after
/// at least 0.9 and at most two seconds of silence. A limit CONFIG SET
/// removes reaches a client already waiting under the old one, which reads the
/// limit again when its deadline passes, and a client that connects after it:
/// both stay open through 1.5 seconds of silence. INFO then reports an uptime
/// of at least the whole seconds since firn listened. On the first route the
/// client that removed the limit sets one of five seconds, under which another
/// client waits, then one of a second, and keeps sending: it reads the limit
/// within a second, as every sending client does, and is closed once it falls
/// silent, after at least 0.9 and at most two seconds, while the waiting
/// client, whose waits under a limit last a second at most, is closed within
/// 2.5 seconds of its last request rather than five. A third client there
/// leaves the replies to its requests unread for 1.5 seconds, more than the
/// limit, and sends again half a second after reading them: its silence counts
/// from the replies, as Redis counts it from its last write, so it stays open.
#[cfg(target_os = "linux")]
#[test]
fn firn_closes_a_client_silent_past_its_idle_limit_on_both_routes() {
    let program = firn();
    for native_ring in [true, false] {
        let what = format!("native ring: {native_ring}");
        let clients: &[u8] = if native_ring { b"5" } else { b"3" };
        let child = program.spawn_on_route(native_ring, &[b"0", clients, b"-", b"1"]);
        let port = reported_port(&child);
        let mut client = connect_when_ready(port);
        let ready = Instant::now();
        client
            .set_read_timeout(Some(Duration::from_secs(10)))
            .expect("bound the client's waits");
        client.write_all(&resp(&["PING"])).expect("send a ping");
        expect_replies(&mut client, b"+PONG\r\n", &what);
        let started = Instant::now();
        let mut rest = [0_u8; 16];
        let read = retry_interrupted(|| client.read(&mut rest))
            .unwrap_or_else(|error| panic!("{what}: the connection stayed open: {error}"));
        let silent = started.elapsed();
        assert_eq!(read, 0, "{what}: {:?}", &rest[..read]);
        assert!(
            silent >= Duration::from_millis(900) && silent <= Duration::from_secs(2),
            "{what}: closed after {silent:?}"
        );
        drop(client);
        let mut changer = connect_when_ready(port);
        changer
            .write_all(&resp(&["CONFIG", "SET", "timeout", "0"]))
            .expect("remove the limit");
        expect_replies(&mut changer, b"+OK\r\n", &what);
        let mut later = connect_when_ready(port);
        later.write_all(&resp(&["PING"])).expect("send a ping");
        expect_replies(&mut later, b"+PONG\r\n", &what);
        expect_silence_for(&mut changer, Duration::from_millis(1500), &what);
        expect_silence(&mut later, &what);
        changer
            .write_all(&resp(&["CONFIG", "GET", "timeout"]))
            .expect("read the limit");
        expect_replies(&mut changer, b"*2\r\n$7\r\ntimeout\r\n$1\r\n0\r\n", &what);
        let listened = ready.elapsed().as_secs();
        changer
            .write_all(&resp(&["INFO", "server"]))
            .expect("ask for the uptime");
        let info = bulk_reply(&mut changer, &what);
        let uptime = info_field(&info, "uptime_in_seconds")
            .and_then(|value| value.parse::<u64>().ok())
            .expect("INFO's uptime_in_seconds");
        assert!(
            listened >= 2 && uptime >= listened,
            "{what}: {uptime} seconds up, {listened} since firn listened"
        );
        later.write_all(&resp(&["PING"])).expect("send a ping");
        expect_replies(&mut later, b"+PONG\r\n", &what);
        drop(later);
        if native_ring {
            changer
                .write_all(&resp(&["CONFIG", "SET", "timeout", "5"]))
                .expect("set a longer limit");
            expect_replies(&mut changer, b"+OK\r\n", &what);
            let mut waiter = connect_when_ready(port);
            waiter.write_all(&resp(&["PING"])).expect("send a ping");
            expect_replies(&mut waiter, b"+PONG\r\n", &what);
            let waited = Instant::now();
            changer
                .write_all(&resp(&["CONFIG", "SET", "timeout", "1"]))
                .expect("set the limit again");
            expect_replies(&mut changer, b"+OK\r\n", &what);
            let reader = what.clone();
            let late = std::thread::spawn(move || read_replies_late(port, &reader));
            let sending = Instant::now();
            let mut last_ping = sending;
            while sending.elapsed() < Duration::from_millis(1300) {
                std::thread::sleep(Duration::from_millis(200));
                changer.write_all(&resp(&["PING"])).expect("keep sending");
                expect_replies(&mut changer, b"+PONG\r\n", &what);
                last_ping = Instant::now();
            }
            expect_closed(&mut waiter, &what);
            let silent = waited.elapsed();
            assert!(
                silent <= Duration::from_millis(2500),
                "{what}: the waiting client closed after {silent:?}"
            );
            expect_closed(&mut changer, &what);
            let silent = last_ping.elapsed();
            assert!(
                silent >= Duration::from_millis(900) && silent <= Duration::from_secs(2),
                "{what}: closed after {silent:?}"
            );
            late.join().expect("the client reading its replies late");
        }
        drop(changer);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "{what}");
    }
}

/// Connects under an idle limit of one second, asks for 24 copies of a
/// 1 MiB value, more than the sockets' buffers hold, so that firn's sends
/// wait while the replies stay unread for 1.5 seconds, then reads them all
/// and, half a second later, expects an answer to PING.
#[cfg(target_os = "linux")]
fn read_replies_late(port: u16, what: &str) {
    const SIZE: usize = 1 << 20;
    const COPIES: usize = 24;
    let mut stream = connect_when_ready(port);
    let mut set = format!("*3\r\n$3\r\nSET\r\n$3\r\nbig\r\n${SIZE}\r\n").into_bytes();
    set.resize(set.len() + SIZE, b'v');
    set.extend_from_slice(b"\r\n");
    stream.write_all(&set).expect("set a large value");
    expect_replies(&mut stream, b"+OK\r\n", what);
    stream
        .write_all(&resp(&["GET", "big"]).repeat(COPIES))
        .expect("ask for the value's copies");
    std::thread::sleep(Duration::from_millis(1500));
    let header = format!("${SIZE}\r\n");
    let mut replies = vec![0_u8; COPIES * (header.len() + SIZE + 2)];
    stream
        .read_exact(&mut replies)
        .unwrap_or_else(|error| panic!("{what}: the copies: {error}"));
    std::thread::sleep(Duration::from_millis(500));
    stream.write_all(&resp(&["PING"])).expect("send a ping");
    expect_replies(&mut stream, b"+PONG\r\n", what);
}

/// firn answers the value types as Redis does. One pipelined batch pushes,
/// ranges and pops a list until it is empty, which removes its key; adds and
/// removes set members; sets and reads hash fields; adds, rescores and pops
/// sorted-set members; refuses a list command on a string and a string command
/// on a hash; sets ten keys in one MSET, a command of eleven arguments; empties
/// the keyspace, keys of every kind and one with an expiry, with FLUSHALL and
/// an option read up to a zero byte, after refusing an unknown option and two
/// options, and FLUSHDB empties it again; and names an unknown command and a
/// command short of arguments as Redis does. Two inline commands close the
/// batch. The expected bytes are those redis-server 7.0.15 returns for the
/// same bytes.
#[cfg(target_os = "linux")]
#[test]
fn firn_answers_the_value_types_as_redis_does() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    let mut batch = Vec::new();
    for request in [
        vec!["RPUSH", "l", "a", "b", "c"],
        vec!["LPUSH", "l", "z"],
        vec!["LRANGE", "l", "0", "-1"],
        vec!["LRANGE", "l", "1", "-2"],
        vec!["LPOP", "l"],
        vec!["RPOP", "l", "2"],
        vec!["LLEN", "l"],
        vec!["RPOP", "l"],
        vec!["EXISTS", "l"],
        vec!["SADD", "s", "a", "b", "c", "a"],
        vec!["SREM", "s", "a", "q"],
        vec!["SCARD", "s"],
        vec!["HSET", "h", "f", "1", "g", "2"],
        vec!["HSET", "h", "f", "3"],
        vec!["HGET", "h", "f"],
        vec!["HGET", "h", "nope"],
        vec!["ZADD", "z", "3", "c", "1", "a", "2", "b"],
        vec!["ZADD", "z", "0", "c"],
        vec!["ZSCORE", "z", "c"],
        vec!["ZPOPMIN", "z", "2"],
        vec!["ZCARD", "z"],
        vec!["SET", "str", "v"],
        vec!["LPUSH", "str", "x"],
        vec!["SADD", "l", "x"],
        vec!["TYPE", "l"],
        vec!["GET", "h"],
        vec![
            "MSET", "k1", "1", "k2", "2", "k3", "3", "k4", "4", "k5", "5",
        ],
        vec!["GET", "k5"],
        vec!["SET", "brief", "v", "PX", "60000"],
        vec!["DBSIZE"],
        vec!["FLUSHALL", "x"],
        vec!["FLUSHDB", "SYNC", "ASYNC"],
        vec!["FLUSHALL", "async\0x"],
        vec!["DBSIZE"],
        vec!["EXISTS", "l", "s", "h", "z", "str", "k1", "brief"],
        vec!["TTL", "brief"],
        vec!["FLUSHDB"],
        vec!["NOPE", "a", "b"],
        vec!["LLEN"],
    ] {
        batch.extend(resp(&request));
    }
    batch.extend_from_slice(b"SET inline yes\r\nGET inline\r\n");
    client.write_all(&batch).expect("send the batch");
    expect_replies(
        &mut client,
        b":3\r\n:4\r\n*4\r\n$1\r\nz\r\n$1\r\na\r\n$1\r\nb\r\n$1\r\nc\r\n*2\r\n$1\r\na\r\n$1\r\nb\r\n$1\r\nz\r\n*2\r\n$1\r\nc\r\n$1\r\nb\r\n:1\r\n$1\r\na\r\n:0\r\n:3\r\n:1\r\n:2\r\n:2\r\n:0\r\n$1\r\n3\r\n$-1\r\n:3\r\n:0\r\n$1\r\n0\r\n*4\r\n$1\r\nc\r\n$1\r\n0\r\n$1\r\na\r\n$1\r\n1\r\n:1\r\n+OK\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n:1\r\n+set\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n+OK\r\n$1\r\n5\r\n+OK\r\n:11\r\n-ERR syntax error\r\n-ERR syntax error\r\n+OK\r\n:0\r\n:0\r\n:-2\r\n+OK\r\n-ERR unknown command 'NOPE', with args beginning with: 'a' 'b' \r\n-ERR wrong number of arguments for 'llen' command\r\n+OK\r\n$3\r\nyes\r\n",
        "the value-type batch",
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn answers list updates, moves, searches and set membership, algebra,
/// stores and random draws as Redis does. The expected bytes are those
/// redis-server 7.0.15 returns for the same requests.
#[cfg(target_os = "linux")]
#[test]
fn firn_answers_the_value_types_as_redis_does_with_lists_and_sets() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    let mut batch = Vec::new();
    for request in [
        vec!["RPUSH", "li", "a", "b", "c", "b", "a"],
        vec!["LINDEX", "li", "-2"],
        vec!["LINDEX", "li", "9"],
        vec!["LINDEX", "li", "x"],
        vec!["LINDEX", "noli", "x"],
        vec!["LPOS", "li", "b"],
        vec!["LPOS", "li", "a", "RANK", "-1", "COUNT", "0"],
        vec!["LPOS", "li", "a", "RANK", "0"],
        vec!["LPOS", "li", "a", "COUNT"],
        vec!["RPUSH", "ls", "a", "b", "c"],
        vec!["LSET", "ls", "-1", "C"],
        vec!["LSET", "ls", "9", "x"],
        vec!["LSET", "nols", "0", "x"],
        vec!["LRANGE", "ls", "0", "-1"],
        vec!["RPUSH", "lr", "a", "b", "a", "b", "a"],
        vec!["LREM", "lr", "-2", "a"],
        vec!["LRANGE", "lr", "0", "-1"],
        vec!["RPUSH", "lin", "a", "b"],
        vec!["LINSERT", "lin", "BEFORE", "b", "x"],
        vec!["LINSERT", "lin", "after\x00junk", "b", "y"],
        vec!["LINSERT", "lin", "BEFORE", "zz", "y"],
        vec!["LINSERT", "lin", "MIDDLE", "b", "y"],
        vec!["LRANGE", "lin", "0", "-1"],
        vec!["RPUSH", "lt", "1", "2", "3", "4", "5"],
        vec!["LTRIM", "lt", "1", "-2"],
        vec!["LRANGE", "lt", "0", "-1"],
        vec!["LPUSHX", "nolx", "z"],
        vec!["RPUSH", "lx", "m"],
        vec!["RPUSHX", "lx", "z"],
        vec!["LPUSHX", "lx", "a"],
        vec!["LRANGE", "lx", "0", "-1"],
        vec!["RPUSH", "lp", "a", "b", "c"],
        vec!["LPOP", "lp", "0"],
        vec!["RPOP", "lp", "2"],
        vec!["RPUSH", "lm", "a", "b", "c"],
        vec!["LMOVE", "lm", "lm2", "LEFT", "RIGHT"],
        vec!["LMOVE", "lm", "lm", "RIGHT", "LEFT"],
        vec!["RPOPLPUSH", "lm", "lm2"],
        vec!["LMOVE", "lm", "lm2", "UP", "LEFT"],
        vec!["SET", "mstr", "v"],
        vec!["LMOVE", "lm", "mstr", "LEFT", "LEFT"],
        vec!["LMOVE", "nolm", "mstr", "LEFT", "LEFT"],
        vec!["LRANGE", "lm", "0", "-1"],
        vec!["LRANGE", "lm2", "0", "-1"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the list batch");
    expect_replies(
        &mut client,
        b":5\r\n$1\r\nb\r\n$-1\r\n-ERR value is not an integer or out of range\r\n$-1\r\n:1\r\n*2\r\n:4\r\n:0\r\n-ERR RANK can't be zero: use 1 to start from the first match, 2 from the second ... or use negative to start from the end of the list\r\n-ERR syntax error\r\n:3\r\n+OK\r\n-ERR index out of range\r\n-ERR no such key\r\n*3\r\n$1\r\na\r\n$1\r\nb\r\n$1\r\nC\r\n:5\r\n:2\r\n*3\r\n$1\r\na\r\n$1\r\nb\r\n$1\r\nb\r\n:2\r\n:3\r\n:4\r\n:-1\r\n-ERR syntax error\r\n*4\r\n$1\r\na\r\n$1\r\nx\r\n$1\r\nb\r\n$1\r\ny\r\n:5\r\n+OK\r\n*3\r\n$1\r\n2\r\n$1\r\n3\r\n$1\r\n4\r\n:0\r\n:1\r\n:2\r\n:3\r\n*3\r\n$1\r\na\r\n$1\r\nm\r\n$1\r\nz\r\n:3\r\n*0\r\n*2\r\n$1\r\nc\r\n$1\r\nb\r\n:3\r\n$1\r\na\r\n$1\r\nc\r\n$1\r\nb\r\n-ERR syntax error\r\n+OK\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n$-1\r\n*1\r\n$1\r\nc\r\n*2\r\n$1\r\nb\r\n$1\r\na\r\n",
        "the list batch",
    );
    let mut batch = Vec::new();
    for request in [
        vec!["SADD", "sm", "a", "b"],
        vec!["SISMEMBER", "sm", "a"],
        vec!["SMISMEMBER", "sm", "a", "z"],
        vec!["SMISMEMBER", "nosm", "a", "b"],
        vec!["SMEMBERS", "nosm"],
        vec!["SRANDMEMBER", "sm", "0"],
        vec!["SRANDMEMBER", "sm", "1", "2"],
        vec!["SRANDMEMBER", "sm", "-9223372036854775808"],
        vec!["SPOP", "sm", "1", "2"],
        vec!["SCARD", "sm"],
        vec!["SADD", "sc1", "a", "b", "c", "d"],
        vec!["SADD", "sc2", "c", "d", "e"],
        vec!["SINTERCARD", "2", "sc1", "sc2"],
        vec!["SINTERCARD", "2", "sc1", "sc2", "LIMIT", "1"],
        vec!["SINTERCARD", "0", "sc1"],
        vec!["SINTERCARD", "3", "sc1", "sc2"],
        vec!["SINTERSTORE", "si", "sc1", "sc2"],
        vec!["SUNIONSTORE", "su", "sc1", "sc2"],
        vec!["SDIFFSTORE", "sd", "sc1", "sc2"],
        vec!["SDIFF", "sc2", "sc1"],
        vec!["SINTER", "sc1", "nosuch"],
        vec!["SUNION", "nosuch"],
        vec!["SINTERSTORE", "si", "sc1", "nosuch"],
        vec!["EXISTS", "si"],
        vec!["SADD", "sv1", "e", "f"],
        vec!["SMOVE", "sv1", "sv2", "e"],
        vec!["SMEMBERS", "sv2"],
        vec!["SMOVE", "sv1", "sv2", "zz"],
        vec!["SMEMBERS", "sv1"],
        vec!["SET", "sstr", "v"],
        vec!["SINTER", "sc1", "sstr"],
        vec!["SMOVE", "nosuch", "sstr", "a"],
        vec!["SUNIONSTORE", "sstr", "sv2"],
        vec!["TYPE", "sstr"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the set batch");
    expect_replies(
        &mut client,
        b":2\r\n:1\r\n*2\r\n:1\r\n:0\r\n*2\r\n:0\r\n:0\r\n*0\r\n*0\r\n-ERR syntax error\r\n-ERR value is out of range, value must between -9223372036854775807 and 9223372036854775807\r\n-ERR syntax error\r\n:2\r\n:4\r\n:3\r\n:2\r\n:1\r\n-ERR numkeys should be greater than 0\r\n-ERR Number of keys can't be greater than number of args\r\n:2\r\n:5\r\n:2\r\n*1\r\n$1\r\ne\r\n*0\r\n*0\r\n:0\r\n:0\r\n:2\r\n:1\r\n*1\r\n$1\r\ne\r\n:0\r\n*1\r\n$1\r\nf\r\n+OK\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n:0\r\n:1\r\n+set\r\n",
        "the set batch",
    );
    // Draws from 60 members: 20 and 59 distinct ones, the two ways firn
    // chooses them, and 90 that must repeat some.
    let members = (0..60)
        .map(|index| format!("m{index:02}"))
        .collect::<Vec<_>>();
    let mut add = vec!["SADD", "mr"];
    add.extend(members.iter().map(String::as_str));
    client.write_all(&resp(&add)).expect("add 60 members");
    expect_replies(&mut client, b":60\r\n", "the members to draw from");
    for (count, distinct) in [(20_i64, true), (59, true), (-90, false)] {
        let what = format!("SRANDMEMBER mr {count}");
        client
            .write_all(&resp(&["SRANDMEMBER", "mr", &count.to_string()]))
            .expect("draw members");
        let length = count.unsigned_abs() as usize;
        assert_eq!(reply_line(&mut client, &what), format!("*{length}\r\n"));
        let mut drawn = Vec::new();
        for _ in 0..length {
            assert_eq!(reply_line(&mut client, &what), "$3\r\n");
            let member = reply_line(&mut client, &what).trim_end().to_owned();
            assert!(members.contains(&member), "{what}: {member}");
            drawn.push(member);
        }
        if distinct {
            drawn.sort();
            drawn.dedup();
            assert_eq!(drawn.len(), length, "{what}: a member repeated");
        }
    }
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn copies and renames value types as Redis does: COPY duplicates a set,
/// hash, sorted set and list, and changing each copy leaves its source intact.
/// REPLACE puts a list in place of a set, and RENAME moves a hash over a list.
/// Further batches cover list updates and moves, set algebra and random draws.
/// The expected bytes are those redis-server 7.0.15 returns for the same requests.
#[cfg(target_os = "linux")]
#[test]
fn firn_copies_and_renames_the_value_types_as_redis_does() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    // COPY needs the final set, hash and sorted-set values from the base case.
    let mut batch = Vec::new();
    for request in [
        vec!["SADD", "s", "b", "c"],
        vec!["HSET", "h", "f", "3", "g", "2"],
        vec!["ZADD", "z", "2", "b"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("seed the values to copy");
    expect_replies(&mut client, b":2\r\n:2\r\n:1\r\n", "the copy sources");
    let mut batch = Vec::new();
    for request in [
        vec!["COPY", "s", "s2"],
        vec!["SADD", "s2", "x"],
        vec!["SCARD", "s"],
        vec!["SCARD", "s2"],
        vec!["COPY", "h", "h2"],
        vec!["HSET", "h2", "f", "9"],
        vec!["HGET", "h", "f"],
        vec!["HGET", "h2", "f"],
        vec!["COPY", "z", "z2"],
        vec!["ZADD", "z2", "5", "q"],
        vec!["ZCARD", "z"],
        vec!["ZPOPMIN", "z2", "2"],
        vec!["RPUSH", "lst", "a", "b", "c"],
        vec!["COPY", "lst", "lst2"],
        vec!["RPOP", "lst2"],
        vec!["LRANGE", "lst", "0", "-1"],
        vec!["COPY", "lst", "s", "REPLACE"],
        vec!["TYPE", "s"],
        vec!["RENAME", "h", "lst"],
        vec!["TYPE", "lst"],
        vec!["EXISTS", "h"],
    ] {
        batch.extend(resp(&request));
    }
    client
        .write_all(&batch)
        .expect("send the copy and rename batch");
    expect_replies(
        &mut client,
        b":1\r\n:1\r\n:2\r\n:3\r\n:1\r\n:0\r\n$1\r\n3\r\n$1\r\n9\r\n:1\r\n:1\r\n:1\r\n*4\r\n$1\r\nb\r\n$1\r\n2\r\n$1\r\nq\r\n$1\r\n5\r\n:3\r\n:1\r\n$1\r\nc\r\n*3\r\n$1\r\na\r\n$1\r\nb\r\n$1\r\nc\r\n:1\r\n+list\r\n+OK\r\n+hash\r\n:0\r\n",
        "the copy and rename batch",
    );
    let mut batch = Vec::new();
    for request in [
        vec!["RPUSH", "li", "a", "b", "c", "b", "a"],
        vec!["LINDEX", "li", "-2"],
        vec!["LINDEX", "li", "9"],
        vec!["LINDEX", "li", "x"],
        vec!["LINDEX", "noli", "x"],
        vec!["LPOS", "li", "b"],
        vec!["LPOS", "li", "a", "RANK", "-1", "COUNT", "0"],
        vec!["LPOS", "li", "a", "RANK", "0"],
        vec!["LPOS", "li", "a", "COUNT"],
        vec!["RPUSH", "ls", "a", "b", "c"],
        vec!["LSET", "ls", "-1", "C"],
        vec!["LSET", "ls", "9", "x"],
        vec!["LSET", "nols", "0", "x"],
        vec!["LRANGE", "ls", "0", "-1"],
        vec!["RPUSH", "lr", "a", "b", "a", "b", "a"],
        vec!["LREM", "lr", "-2", "a"],
        vec!["LRANGE", "lr", "0", "-1"],
        vec!["RPUSH", "lin", "a", "b"],
        vec!["LINSERT", "lin", "BEFORE", "b", "x"],
        vec!["LINSERT", "lin", "after\x00junk", "b", "y"],
        vec!["LINSERT", "lin", "BEFORE", "zz", "y"],
        vec!["LINSERT", "lin", "MIDDLE", "b", "y"],
        vec!["LRANGE", "lin", "0", "-1"],
        vec!["RPUSH", "lt", "1", "2", "3", "4", "5"],
        vec!["LTRIM", "lt", "1", "-2"],
        vec!["LRANGE", "lt", "0", "-1"],
        vec!["LPUSHX", "nolx", "z"],
        vec!["RPUSH", "lx", "m"],
        vec!["RPUSHX", "lx", "z"],
        vec!["LPUSHX", "lx", "a"],
        vec!["LRANGE", "lx", "0", "-1"],
        vec!["RPUSH", "lp", "a", "b", "c"],
        vec!["LPOP", "lp", "0"],
        vec!["RPOP", "lp", "2"],
        vec!["RPUSH", "lm", "a", "b", "c"],
        vec!["LMOVE", "lm", "lm2", "LEFT", "RIGHT"],
        vec!["LMOVE", "lm", "lm", "RIGHT", "LEFT"],
        vec!["RPOPLPUSH", "lm", "lm2"],
        vec!["LMOVE", "lm", "lm2", "UP", "LEFT"],
        vec!["SET", "mstr", "v"],
        vec!["LMOVE", "lm", "mstr", "LEFT", "LEFT"],
        vec!["LMOVE", "nolm", "mstr", "LEFT", "LEFT"],
        vec!["LRANGE", "lm", "0", "-1"],
        vec!["LRANGE", "lm2", "0", "-1"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the list batch");
    expect_replies(
        &mut client,
        b":5\r\n$1\r\nb\r\n$-1\r\n-ERR value is not an integer or out of range\r\n$-1\r\n:1\r\n*2\r\n:4\r\n:0\r\n-ERR RANK can't be zero: use 1 to start from the first match, 2 from the second ... or use negative to start from the end of the list\r\n-ERR syntax error\r\n:3\r\n+OK\r\n-ERR index out of range\r\n-ERR no such key\r\n*3\r\n$1\r\na\r\n$1\r\nb\r\n$1\r\nC\r\n:5\r\n:2\r\n*3\r\n$1\r\na\r\n$1\r\nb\r\n$1\r\nb\r\n:2\r\n:3\r\n:4\r\n:-1\r\n-ERR syntax error\r\n*4\r\n$1\r\na\r\n$1\r\nx\r\n$1\r\nb\r\n$1\r\ny\r\n:5\r\n+OK\r\n*3\r\n$1\r\n2\r\n$1\r\n3\r\n$1\r\n4\r\n:0\r\n:1\r\n:2\r\n:3\r\n*3\r\n$1\r\na\r\n$1\r\nm\r\n$1\r\nz\r\n:3\r\n*0\r\n*2\r\n$1\r\nc\r\n$1\r\nb\r\n:3\r\n$1\r\na\r\n$1\r\nc\r\n$1\r\nb\r\n-ERR syntax error\r\n+OK\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n$-1\r\n*1\r\n$1\r\nc\r\n*2\r\n$1\r\nb\r\n$1\r\na\r\n",
        "the list batch",
    );
    let mut batch = Vec::new();
    for request in [
        vec!["SADD", "sm", "a", "b"],
        vec!["SISMEMBER", "sm", "a"],
        vec!["SMISMEMBER", "sm", "a", "z"],
        vec!["SMISMEMBER", "nosm", "a", "b"],
        vec!["SMEMBERS", "nosm"],
        vec!["SRANDMEMBER", "sm", "0"],
        vec!["SRANDMEMBER", "sm", "1", "2"],
        vec!["SRANDMEMBER", "sm", "-9223372036854775808"],
        vec!["SPOP", "sm", "1", "2"],
        vec!["SCARD", "sm"],
        vec!["SADD", "sc1", "a", "b", "c", "d"],
        vec!["SADD", "sc2", "c", "d", "e"],
        vec!["SINTERCARD", "2", "sc1", "sc2"],
        vec!["SINTERCARD", "2", "sc1", "sc2", "LIMIT", "1"],
        vec!["SINTERCARD", "0", "sc1"],
        vec!["SINTERCARD", "3", "sc1", "sc2"],
        vec!["SINTERSTORE", "si", "sc1", "sc2"],
        vec!["SUNIONSTORE", "su", "sc1", "sc2"],
        vec!["SDIFFSTORE", "sd", "sc1", "sc2"],
        vec!["SDIFF", "sc2", "sc1"],
        vec!["SINTER", "sc1", "nosuch"],
        vec!["SUNION", "nosuch"],
        vec!["SINTERSTORE", "si", "sc1", "nosuch"],
        vec!["EXISTS", "si"],
        vec!["SADD", "sv1", "e", "f"],
        vec!["SMOVE", "sv1", "sv2", "e"],
        vec!["SMEMBERS", "sv2"],
        vec!["SMOVE", "sv1", "sv2", "zz"],
        vec!["SMEMBERS", "sv1"],
        vec!["SET", "sstr", "v"],
        vec!["SINTER", "sc1", "sstr"],
        vec!["SMOVE", "nosuch", "sstr", "a"],
        vec!["SUNIONSTORE", "sstr", "sv2"],
        vec!["TYPE", "sstr"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the set batch");
    expect_replies(
        &mut client,
        b":2\r\n:1\r\n*2\r\n:1\r\n:0\r\n*2\r\n:0\r\n:0\r\n*0\r\n*0\r\n-ERR syntax error\r\n-ERR value is out of range, value must between -9223372036854775807 and 9223372036854775807\r\n-ERR syntax error\r\n:2\r\n:4\r\n:3\r\n:2\r\n:1\r\n-ERR numkeys should be greater than 0\r\n-ERR Number of keys can't be greater than number of args\r\n:2\r\n:5\r\n:2\r\n*1\r\n$1\r\ne\r\n*0\r\n*0\r\n:0\r\n:0\r\n:2\r\n:1\r\n*1\r\n$1\r\ne\r\n:0\r\n*1\r\n$1\r\nf\r\n+OK\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n:0\r\n:1\r\n+set\r\n",
        "the set batch",
    );
    // Draws from 60 members: 20 and 59 distinct ones, the two ways firn
    // chooses them, and 90 that must repeat some.
    let members = (0..60)
        .map(|index| format!("m{index:02}"))
        .collect::<Vec<_>>();
    let mut add = vec!["SADD", "mr"];
    add.extend(members.iter().map(String::as_str));
    client.write_all(&resp(&add)).expect("add 60 members");
    expect_replies(&mut client, b":60\r\n", "the members to draw from");
    for (count, distinct) in [(20_i64, true), (59, true), (-90, false)] {
        let what = format!("SRANDMEMBER mr {count}");
        client
            .write_all(&resp(&["SRANDMEMBER", "mr", &count.to_string()]))
            .expect("draw members");
        let length = count.unsigned_abs() as usize;
        assert_eq!(reply_line(&mut client, &what), format!("*{length}\r\n"));
        let mut drawn = Vec::new();
        for _ in 0..length {
            assert_eq!(reply_line(&mut client, &what), "$3\r\n");
            let member = reply_line(&mut client, &what).trim_end().to_owned();
            assert!(members.contains(&member), "{what}: {member}");
            drawn.push(member);
        }
        if distinct {
            drawn.sort();
            drawn.dedup();
            assert_eq!(drawn.len(), length, "{what}: a member repeated");
        }
    }
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// The exact decimal expansion of `m / 2^k`, which has `k` digits after the
/// point: `m * 5^k` with the point placed `k` digits from its end.
#[cfg(target_os = "linux")]
fn dyadic_decimal(m: u64, k: usize) -> String {
    let mut digits: Vec<u8> = m.to_string().bytes().rev().map(|b| b - b'0').collect();
    for _ in 0..k {
        let mut carry = 0;
        for digit in &mut digits {
            let value = *digit * 5 + carry;
            *digit = value % 10;
            carry = value / 10;
        }
        if carry > 0 {
            digits.push(carry);
        }
    }
    digits.resize(digits.len().max(k + 1), 0);
    let text: String = digits
        .iter()
        .rev()
        .map(|digit| char::from(b'0' + digit))
        .collect();
    let (whole, fraction) = text.split_at(text.len() - k);
    format!("{whole}.{fraction}")
}

/// firn reads and writes sorted-set scores as Redis does. Each score is added
/// with `ZADD`, read back with `ZSCORE` and popped with `ZPOPMIN`. Decimal text
/// rounds to the nearest double with ties to even: at the two halfway points
/// past 2^53, at the 752-digit halfway point below the smallest subnormal,
/// which rounds to zero and is refused as Redis refuses an underflow, and at
/// the 768-digit halfway points on either side of the smallest normal double,
/// which round up to it and down to it. A nonzero digit after a halfway point
/// breaks its tie, also when it lies past the 800th significant digit, both
/// after hundreds of digits and after a halfway point of at most 19 digits
/// followed by zeros, and a digit taken away keeps the value below it.
/// Hexadecimal text rounds as decimal text does, a nonzero digit past the bits
/// kept breaking a tie, a subnormal rounding to the smallest one, and a value
/// rounded past the largest double refused, also with an exponent past the
/// range of i64;
/// infinities and arguments of 400 and 1,000 digits are read as strtod reads
/// them; NaN, overflow, a leading or trailing space, an empty argument and a
/// zero byte are refused. Every score is written as %.17g writes it, ties at
/// the seventeenth digit to even, in exponential notation below 10^-4 and from
/// 10^17; negative zero is kept as 0, as Redis keeps it in a sorted set it
/// encodes as a listpack. Members at infinite, subnormal, zero and equal scores
/// pop in Redis's order. An option word before the first score, in either case
/// and compared up to a zero byte as strcasecmp compares it, is a syntax
/// error, while one in a later score's place is an invalid score. The expected
/// replies are redis-server 7.0.15's.
#[cfg(target_os = "linux")]
#[test]
fn firn_reads_and_writes_scores_as_redis_does() {
    let half_smallest = dyadic_decimal(1, 1075);
    let half_smallest_above = format!("{half_smallest}1");
    let half_smallest_far_above = format!("{half_smallest}{}1", "0".repeat(60));
    let below_normal = dyadic_decimal((1 << 53) - 1, 1075);
    let below_normal_below = format!(
        "{}4{}",
        &below_normal[..below_normal.len() - 1],
        "9".repeat(20)
    );
    let above_normal = dyadic_decimal((1 << 53) + 1, 1075);
    let above_normal_far_above = format!("{above_normal}{}1", "0".repeat(40));
    let short_tie_far_above = format!("9007199254740993.{}1", "0".repeat(784));
    let scaled_tie_far_above = format!("5.{}1e22", "0".repeat(799));
    let long_zeros = format!("0.{}1e401", "0".repeat(400));
    let long_thirds = format!("3.{}", "3".repeat(1000));
    let cases: [(&str, Option<&str>); 49] = [
        ("1.5", Some("1.5")),
        ("-2.5e-3", Some("-0.0025000000000000001")),
        ("0.1", Some("0.10000000000000001")),
        ("1e23", Some("9.9999999999999992e+22")),
        ("9007199254740993", Some("9007199254740992")),
        ("9007199254740995", Some("9007199254740996")),
        ("2.2250738585072011e-308", Some("2.2250738585072009e-308")),
        ("4.9e-324", Some("4.9406564584124654e-324")),
        ("2.4703282292062327e-324", None),
        ("2.4703282292062328e-324", Some("4.9406564584124654e-324")),
        (&half_smallest, None),
        (&half_smallest_above, Some("4.9406564584124654e-324")),
        (&half_smallest_far_above, Some("4.9406564584124654e-324")),
        (&below_normal, Some("2.2250738585072014e-308")),
        (&below_normal_below, Some("2.2250738585072009e-308")),
        (&above_normal, Some("2.2250738585072014e-308")),
        (&above_normal_far_above, Some("2.2250738585072019e-308")),
        (&short_tie_far_above, Some("9007199254740994")),
        (&scaled_tie_far_above, Some("5.0000000000000004e+22")),
        ("1.7976931348623158e308", Some("1.7976931348623157e+308")),
        ("1.7976931348623159e308", None),
        ("1e-400", None),
        (&long_zeros, Some("1")),
        (&long_thirds, Some("3.3333333333333335")),
        ("inf", Some("inf")),
        ("-Infinity", Some("-inf")),
        ("nan", None),
        ("infinit", None),
        ("0x1.8p1", Some("3")),
        ("0x1.00000000000008p0", Some("1")),
        ("0x1.000000000000080001p0", Some("1.0000000000000002")),
        ("0x1.fffffffffffff8p1023", None),
        ("0x1.fffffffffffff8p99999999999999999999", None),
        ("0x3p-1076", Some("4.9406564584124654e-324")),
        ("0x1p-1075", None),
        ("1125899906842623.75", Some("1125899906842623.8")),
        ("1125899906842623.25", Some("1125899906842623.2")),
        ("0.0001", Some("0.0001")),
        ("0.00001", Some("1.0000000000000001e-05")),
        ("99999999999999984", Some("99999999999999984")),
        ("1e17", Some("1e+17")),
        ("-0", Some("0")),
        (" 1", None),
        ("1 ", None),
        ("1e", None),
        ("", None),
        ("1\0", None),
        ("+.5", Some("0.5")),
        ("007", Some("7")),
    ];
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    let mut batch = Vec::new();
    let mut expected = Vec::new();
    for (score, written) in cases {
        batch.extend(resp(&["ZADD", "z", score, "m"]));
        batch.extend(resp(&["ZSCORE", "z", "m"]));
        batch.extend(resp(&["ZPOPMIN", "z"]));
        match written {
            Some(written) => expected.extend(
                format!(
                    ":1\r\n${length}\r\n{written}\r\n*2\r\n$1\r\nm\r\n${length}\r\n{written}\r\n",
                    length = written.len()
                )
                .bytes(),
            ),
            None => expected.extend_from_slice(b"-ERR value is not a valid float\r\n$-1\r\n*0\r\n"),
        }
    }
    batch.extend(resp(&[
        "ZADD", "o", "inf", "top", "-inf", "bottom", "1.5", "b", "1.5", "a", "0", "zero", "-0",
        "negative", "4.9e-324", "tiny", "-1e308", "low", "2.5e-3", "small",
    ]));
    batch.extend(resp(&["ZPOPMIN", "o", "20"]));
    let popped = [
        "bottom",
        "-inf",
        "low",
        "-1e+308",
        "negative",
        "0",
        "zero",
        "0",
        "tiny",
        "4.9406564584124654e-324",
        "small",
        "0.0025000000000000001",
        "a",
        "1.5",
        "b",
        "1.5",
        "top",
        "inf",
    ];
    expected.extend(format!(":9\r\n*{}\r\n", popped.len()).bytes());
    for item in popped {
        expected.extend(format!("${}\r\n{item}\r\n", item.len()).bytes());
    }
    batch.extend(resp(&["ZADD", "q", "nx", "m"]));
    batch.extend(resp(&["ZADD", "q", "Ch", "m"]));
    batch.extend(resp(&["ZADD", "q", "gt\0x", "m"]));
    batch.extend(resp(&["ZADD", "q", "1", "a", "nx", "b"]));
    batch.extend(resp(&["ZCARD", "q"]));
    expected.extend_from_slice(
        b"-ERR syntax error\r\n-ERR syntax error\r\n-ERR syntax error\r\n-ERR value is not a valid float\r\n:0\r\n",
    );
    client.write_all(&batch).expect("send the batch");
    expect_replies(&mut client, &expected, "the score batch");
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn keeps strings of at most 24 bytes inside the keyspace and longer ones
/// in allocations of their own. Keys, members, fields and values of exactly 24
/// bytes and of 25 bytes sharing those 24, and a key differing from them only
/// in its last byte, stay distinct in every kind of value, and a number that
/// `INCR` rewrites to a different length reads back whole. A string `APPEND`
/// or `SETRANGE` grows from 23 or 24 bytes past 24 reads back whole, as does
/// one `SETRANGE` creates on either side of the limit, its gap filled with
/// zero bytes, and `GETRANGE` and `STRLEN` read either form; the expected
/// replies are redis-server 7.0.15's to the same requests.
#[cfg(target_os = "linux")]
#[test]
fn firn_keeps_strings_at_and_past_the_inline_length_apart() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    let at = format!("{}x", "a".repeat(23));
    let past = format!("{at}y");
    let other = format!("{}z", "a".repeat(23));
    let (a, b, c) = (at.as_str(), past.as_str(), other.as_str());
    let short_value = "v".repeat(24);
    let long_value = "v".repeat(25);
    let (v24, v25) = (short_value.as_str(), long_value.as_str());
    let short_run = "a".repeat(23);
    let a23 = short_run.as_str();
    let wide = format!("1{}", "0".repeat(25));
    let mut batch = Vec::new();
    for request in [
        vec!["SET", a, "1"],
        vec!["SET", b, "2"],
        vec!["SET", c, "3"],
        vec!["GET", a],
        vec!["GET", b],
        vec!["GET", c],
        vec!["INCR", a],
        vec!["INCR", b],
        vec!["GET", a],
        vec!["GET", b],
        vec!["SET", "k", v24],
        vec!["GET", "k"],
        vec!["SET", "k", v25],
        vec!["GET", "k"],
        vec!["SET", "k", v24],
        vec!["GET", "k"],
        vec!["SET", "m", "9223372036854775806"],
        vec!["INCR", "m"],
        vec!["INCR", "m"],
        vec!["GET", "m"],
        vec!["SET", "neg", "-9223372036854775807"],
        vec!["INCR", "neg"],
        vec!["GET", "neg"],
        vec!["SET", "wide", wide.as_str()],
        vec!["INCR", "wide"],
        vec!["SADD", "s", a, b, c, a],
        vec!["SCARD", "s"],
        vec!["SREM", "s", a],
        vec!["SCARD", "s"],
        vec!["SREM", "s", a, b],
        vec!["SCARD", "s"],
        vec!["HSET", "h", a, v25, b, v24],
        vec!["HGET", "h", a],
        vec!["HGET", "h", b],
        vec!["HGET", "h", c],
        vec!["ZADD", "z", "1", a, "2", b, "3", c],
        vec!["ZSCORE", "z", b],
        vec!["ZADD", "z", "0", b],
        vec!["ZPOPMIN", "z", "2"],
        vec!["LPUSH", "l", a, b],
        vec!["LRANGE", "l", "0", "-1"],
        vec!["EXISTS", a, b, c],
        vec!["DEL", a, b],
        vec!["EXISTS", a, b, c],
        vec!["MSET", a, v25, b, v24],
        vec!["GET", a],
        vec!["GET", b],
        vec!["SET", "p", a23],
        vec!["APPEND", "p", "b"],
        vec!["APPEND", "p", "c"],
        vec!["GET", "p"],
        vec!["GETRANGE", "p", "22", "24"],
        vec!["STRLEN", "p"],
        vec!["SET", "q", v24],
        vec!["SETRANGE", "q", "24", "w"],
        vec!["GET", "q"],
        vec!["SETRANGE", "q", "0", "W"],
        vec!["GET", "q"],
        vec!["STRLEN", "q"],
        vec!["SETRANGE", "q", "30", "Z"],
        vec!["GET", "q"],
        vec!["APPEND", "q", "d"],
        vec!["SETRANGE", "r", "30", "end"],
        vec!["GET", "r"],
        vec!["SETRANGE", "gap", "3", "x"],
        vec!["GET", "gap"],
        vec!["GETRANGE", "gap", "-1", "-1"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the batch");
    expect_replies(
        &mut client,
        b"+OK\r\n+OK\r\n+OK\r\n$1\r\n1\r\n$1\r\n2\r\n$1\r\n3\r\n:2\r\n:3\r\n$1\r\n2\r\n$1\r\n3\r\n+OK\r\n$24\r\nvvvvvvvvvvvvvvvvvvvvvvvv\r\n+OK\r\n$25\r\nvvvvvvvvvvvvvvvvvvvvvvvvv\r\n+OK\r\n$24\r\nvvvvvvvvvvvvvvvvvvvvvvvv\r\n+OK\r\n:9223372036854775807\r\n-ERR increment or decrement would overflow\r\n$19\r\n9223372036854775807\r\n+OK\r\n:-9223372036854775806\r\n$20\r\n-9223372036854775806\r\n+OK\r\n-ERR value is not an integer or out of range\r\n:3\r\n:3\r\n:1\r\n:2\r\n:1\r\n:1\r\n:2\r\n$25\r\nvvvvvvvvvvvvvvvvvvvvvvvvv\r\n$24\r\nvvvvvvvvvvvvvvvvvvvvvvvv\r\n$-1\r\n:3\r\n$1\r\n2\r\n:0\r\n*4\r\n$25\r\naaaaaaaaaaaaaaaaaaaaaaaxy\r\n$1\r\n0\r\n$24\r\naaaaaaaaaaaaaaaaaaaaaaax\r\n$1\r\n1\r\n:2\r\n*2\r\n$25\r\naaaaaaaaaaaaaaaaaaaaaaaxy\r\n$24\r\naaaaaaaaaaaaaaaaaaaaaaax\r\n:3\r\n:2\r\n:1\r\n+OK\r\n$25\r\nvvvvvvvvvvvvvvvvvvvvvvvvv\r\n$24\r\nvvvvvvvvvvvvvvvvvvvvvvvv\r\n+OK\r\n:24\r\n:25\r\n$25\r\naaaaaaaaaaaaaaaaaaaaaaabc\r\n$3\r\nabc\r\n:25\r\n+OK\r\n:25\r\n$25\r\nvvvvvvvvvvvvvvvvvvvvvvvvw\r\n:25\r\n$25\r\nWvvvvvvvvvvvvvvvvvvvvvvvw\r\n:25\r\n:31\r\n$31\r\nWvvvvvvvvvvvvvvvvvvvvvvvw\x00\x00\x00\x00\x00Z\r\n:32\r\n:33\r\n$33\r\n\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00\x00end\r\n:4\r\n$4\r\n\x00\x00\x00x\r\n$1\r\nx\r\n",
        "the strings around the inline length",
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn answers the string commands as Redis does. `SET` reads its options as
/// Redis 7.0.15 reads them: NX and XX store only in place of an absent key or
/// over a live one; GET answers the string the key held, or nil, and refuses a
/// key of another kind, storing nothing; KEEPTTL keeps the key's expiry where a
/// plain `SET` removes it; a later EX replaces an earlier one; a word is
/// compared in either case up to a zero byte; an expiry option needs an amount;
/// an option beside one it excludes, or one only `GETEX` takes, is a syntax
/// error; and an absolute expiry already past leaves the key expired at once.
/// `SETNX`, `SETEX`, `PSETEX`, `GETSET` and `GETDEL` answer as Redis does, and
/// `GETEX` reads its amount only once it has found a live string, and removes
/// the key for an absolute expiry already past, which `DBSIZE` then no longer
/// counts. `APPEND` of nothing creates an empty string; `GETRANGE` and
/// `SUBSTR` count negative indices from the end, clamp both to the string and
/// answer the empty string for an absent key or a range ending before it
/// starts; `SETRANGE` of nothing changes nothing, refuses a negative offset,
/// and refuses a string past 512 MiB, its offset and length summed without
/// overflow; each refuses another kind. `INCRBY`, `DECR` and `DECRBY` add
/// with Redis's overflow checks, `DECRBY` refusing the least i64 before it
/// reads the key, and keep the key's expiry. `INCRBYFLOAT` adds in x87 long
/// double arithmetic and writes the sum as Redis's `%.17Lf` with its trailing
/// zeros dropped: 10.5 plus 0.1 is 10.6, where doubles would give
/// 10.59999999999999964; hexadecimal text reads; text halfway between two
/// long doubles reads to the even one both ways, unless a digit far after the
/// halfway point breaks the tie; a tie at the seventeenth digit after the
/// point writes to even both ways; a subnormal sum, and negative zero, write
/// 0; a sum near the largest double writes all 309 digits, and one past the
/// largest long double is refused, as are an infinity, NaN, a leading space,
/// a zero byte and a value that is not a number, after a key of another kind.
/// The expected replies are redis-server 7.0.15's to the same requests.
#[cfg(target_os = "linux")]
#[test]
fn firn_answers_string_commands_as_redis_does() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    let mut batch = Vec::new();
    for request in [
        vec!["SET", "k", "v", "nx\0zz"],
        vec!["SET", "k", "v2", "xx", "GET"],
        vec!["SET", "k", "v3", "EX", "10", "EX", "20"],
        vec!["TTL", "k"],
        vec!["SET", "k", "v4", "NX", "XX"],
        vec!["SET", "k", "v4", "KEEPTTL", "EX", "5"],
        vec!["SET", "k", "v4", "EX", "5", "KEEPTTL"],
        vec!["SET", "k", "v5", "KEEPTTL"],
        vec!["TTL", "k"],
        vec!["SET", "k", "v6"],
        vec!["TTL", "k"],
        vec!["SET", "k", "v7", "EX"],
        vec!["SET", "k", "v7", "EX", "NX"],
        vec!["SET", "k", "v7", "EX", "0"],
        vec!["SET", "k", "v8", "GET", "GET"],
        vec!["LPUSH", "l", "a"],
        vec!["SET", "l", "x", "GET"],
        vec!["SET", "l", "x", "NX", "GET"],
        vec!["TYPE", "l"],
        vec!["SET", "n", "x", "NX", "GET"],
        vec!["SET", "n", "y", "NX", "GET"],
        vec!["SET", "absent", "y", "XX", "GET"],
        vec!["SET", "absent", "y", "XX"],
        vec!["EXISTS", "absent"],
        vec!["SET", "k", "v", "keepttl\0x"],
        vec!["SET", "k", "v", "GET", "PERSIST"],
        vec!["SET", "k", "v", ""],
        vec!["SET", "k", "v", "PXAT", "1"],
        vec!["GET", "k"],
        vec!["SET", "l", "x"],
        vec!["GET", "l"],
        vec!["SETNX", "k", "x"],
        vec!["SETNX", "k", "y"],
        vec!["SETEX", "s", "100", "v"],
        vec!["TTL", "s"],
        vec!["SETEX", "s", "0", "v"],
        vec!["SETEX", "s", "abc", "v"],
        vec!["PSETEX", "s", "-5", "v"],
        vec!["PSETEX", "s", "100000", "v"],
        vec!["TTL", "s"],
        vec!["GETSET", "s", "w"],
        vec!["TTL", "s"],
        vec!["GETSET", "nope", "w"],
        vec!["LPUSH", "l2", "a"],
        vec!["GETSET", "l2", "w"],
        vec!["GETDEL", "l2"],
        vec!["GETDEL", "nope"],
        vec!["GETDEL", "nope"],
        vec!["SET", "g", "val"],
        vec!["GETEX", "g"],
        vec!["GETEX", "g", "EX", "100"],
        vec!["TTL", "g"],
        vec!["GETEX", "g", "PERSIST"],
        vec!["TTL", "g"],
        vec!["GETEX", "g", "NX"],
        vec!["GETEX", "g", "EX", "abc"],
        vec!["GETEX", "missing", "EX", "abc"],
        vec!["GETEX", "l2", "EX", "abc"],
        vec!["GETEX", "g", "EX", "0"],
        vec!["GETEX", "g", "EX", "10", "PERSIST"],
        vec!["GETEX", "g", "PXAT", "1"],
        vec!["DBSIZE"],
        vec!["GETEX", "g"],
        vec!["SET", "r", "hello"],
        vec!["APPEND", "l2", "x"],
        vec!["APPEND", "newa", ""],
        vec!["EXISTS", "newa"],
        vec!["STRLEN", "nope"],
        vec!["STRLEN", "l2"],
        vec!["GETRANGE", "r", "0", "4"],
        vec!["GETRANGE", "r", "-3", "-1"],
        vec!["GETRANGE", "r", "-1", "-5"],
        vec!["GETRANGE", "r", "3", "1"],
        vec!["GETRANGE", "r", "0", "-100"],
        vec!["GETRANGE", "r", "-100", "100"],
        vec!["GETRANGE", "r", "100", "200"],
        vec!["GETRANGE", "r", "x", "1"],
        vec!["GETRANGE", "r", "1", "x"],
        vec!["GETRANGE", "nope", "0", "1"],
        vec!["GETRANGE", "nope", "x", "1"],
        vec!["GETRANGE", "l2", "0", "1"],
        vec![
            "GETRANGE",
            "r",
            "-9223372036854775808",
            "9223372036854775807",
        ],
        vec!["GETRANGE", "r", "-10", "-20"],
        vec!["GETRANGE", "r", "-20", "-10"],
        vec!["SUBSTR", "r", "1", "3"],
        vec!["SETRANGE", "r", "-1", "x"],
        vec!["SETRANGE", "r", "x", "x"],
        vec!["SETRANGE", "nope", "5", ""],
        vec!["EXISTS", "nope"],
        vec!["SETRANGE", "r", "99999999999", ""],
        vec!["SETRANGE", "nope", "536870911", "ab"],
        vec!["SETRANGE", "nope", "9223372036854775807", "ab"],
        vec!["SETRANGE", "r", "536870911", "ab"],
        vec!["SETRANGE", "l2", "0", ""],
        vec!["GET", "r"],
        vec!["INCRBY", "i", "5"],
        vec!["INCRBY", "i", "x"],
        vec!["INCRBY", "i", "-10"],
        vec!["DECR", "i"],
        vec!["DECR", "fresh"],
        vec!["DECRBY", "i", "-9223372036854775808"],
        vec!["DECRBY", "i", "9223372036854775802"],
        vec!["DECRBY", "i", "1"],
        vec!["INCRBY", "i", "-1"],
        vec!["INCRBY", "i", "9223372036854775807"],
        vec!["INCRBY", "l2", "1"],
        vec!["DECRBY", "l2", "-9223372036854775808"],
        vec!["DECR", "l2"],
        vec!["SET", "t", "5", "PXAT", "99999999999999"],
        vec!["INCRBY", "t", "2"],
        vec!["DECRBY", "t", "3"],
        vec!["PEXPIRETIME", "t"],
        vec!["INCRBY", "i", " 1"],
        vec!["SET", "fl", "10.5"],
        vec!["INCRBYFLOAT", "fl", "0.1"],
        vec!["INCRBYFLOAT", "fl", "-10.6"],
        vec!["SET", "fl2", "3.0e3"],
        vec!["INCRBYFLOAT", "fl2", "1.0e3"],
        vec!["SET", "fl3", "0x1p3"],
        vec!["INCRBYFLOAT", "fl3", "0x1.8p1"],
        vec!["SET", "fl4", "0.000003814697265625"],
        vec!["INCRBYFLOAT", "fl4", "0"],
        vec!["SET", "fl5", "0.000011444091796875"],
        vec!["INCRBYFLOAT", "fl5", "0"],
        vec!["INCRBYFLOAT", "nofl", "1e-4940"],
        vec!["GET", "nofl"],
        vec!["SET", "neg", "-0.0"],
        vec!["INCRBYFLOAT", "neg", "0"],
        vec!["INCRBYFLOAT", "fl", "inf"],
        vec!["INCRBYFLOAT", "fl", "nan"],
        vec!["INCRBYFLOAT", "fl", " 1"],
        vec!["INCRBYFLOAT", "fl", "1.5\0abc"],
        vec!["SET", "bad", "abc"],
        vec!["INCRBYFLOAT", "bad", "1"],
        vec!["INCRBYFLOAT", "l2", "1"],
        vec!["INCRBYFLOAT", "l2", "abc"],
        vec!["SET", "huge", "1.18973149535723176502e4932"],
        vec!["INCRBYFLOAT", "huge", "1.18973149535723176502e4932"],
        vec!["SET", "fe", "5", "PXAT", "99999999999999"],
        vec!["INCRBYFLOAT", "fe", "1.5"],
        vec!["PEXPIRETIME", "fe"],
        vec!["SET", "big", "15.5"],
        vec!["INCRBYFLOAT", "big", "1.7976931348623157e308"],
        vec!["INCRBYFLOAT", "tie1", "18446744073709551617"],
        vec!["INCRBYFLOAT", "tie2", "18446744073709551619"],
        vec![
            "INCRBYFLOAT",
            "tie3",
            "18446744073709551617.0000000000000000000000001",
        ],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the string batch");
    expect_replies(
        &mut client,
        b"+OK\r\n$1\r\nv\r\n+OK\r\n:20\r\n-ERR syntax error\r\n-ERR syntax error\r\n-ERR syntax error\r\n+OK\r\n:20\r\n+OK\r\n:-1\r\n-ERR syntax error\r\n-ERR value is not an integer or out of range\r\n-ERR invalid expire time in 'set' command\r\n$2\r\nv6\r\n:1\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n+list\r\n$-1\r\n$1\r\nx\r\n$-1\r\n$-1\r\n:0\r\n+OK\r\n-ERR syntax error\r\n-ERR syntax error\r\n+OK\r\n$-1\r\n+OK\r\n$1\r\nx\r\n:1\r\n:0\r\n+OK\r\n:100\r\n-ERR invalid expire time in 'setex' command\r\n-ERR value is not an integer or out of range\r\n-ERR invalid expire time in 'psetex' command\r\n+OK\r\n:100\r\n$1\r\nv\r\n:-1\r\n$-1\r\n:1\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n$1\r\nw\r\n$-1\r\n+OK\r\n$3\r\nval\r\n$3\r\nval\r\n:100\r\n$3\r\nval\r\n:-1\r\n-ERR syntax error\r\n-ERR value is not an integer or out of range\r\n$-1\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n-ERR invalid expire time in 'getex' command\r\n-ERR syntax error\r\n$3\r\nval\r\n:5\r\n$-1\r\n+OK\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n:0\r\n:1\r\n:0\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n$5\r\nhello\r\n$3\r\nllo\r\n$0\r\n\r\n$0\r\n\r\n$1\r\nh\r\n$5\r\nhello\r\n$0\r\n\r\n-ERR value is not an integer or out of range\r\n-ERR value is not an integer or out of range\r\n$0\r\n\r\n-ERR value is not an integer or out of range\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n$5\r\nhello\r\n$0\r\n\r\n$1\r\nh\r\n$3\r\nell\r\n-ERR offset is out of range\r\n-ERR value is not an integer or out of range\r\n:0\r\n:0\r\n:5\r\n-ERR string exceeds maximum allowed size (proto-max-bulk-len)\r\n-ERR string exceeds maximum allowed size (proto-max-bulk-len)\r\n-ERR string exceeds maximum allowed size (proto-max-bulk-len)\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n$5\r\nhello\r\n:5\r\n-ERR value is not an integer or out of range\r\n:-5\r\n:-6\r\n:-1\r\n-ERR decrement would overflow\r\n:-9223372036854775808\r\n-ERR increment or decrement would overflow\r\n-ERR increment or decrement would overflow\r\n:-1\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n-ERR decrement would overflow\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n+OK\r\n:7\r\n:4\r\n:99999999999999\r\n-ERR value is not an integer or out of range\r\n+OK\r\n$4\r\n10.6\r\n$1\r\n0\r\n+OK\r\n$4\r\n4000\r\n+OK\r\n$2\r\n11\r\n+OK\r\n$19\r\n0.00000381469726562\r\n+OK\r\n$19\r\n0.00001144409179688\r\n$1\r\n0\r\n$1\r\n0\r\n+OK\r\n$1\r\n0\r\n-ERR increment would produce NaN or Infinity\r\n-ERR value is not a valid float\r\n-ERR value is not a valid float\r\n-ERR value is not a valid float\r\n+OK\r\n-ERR value is not a valid float\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n+OK\r\n-ERR increment would produce NaN or Infinity\r\n+OK\r\n$3\r\n6.5\r\n:99999999999999\r\n+OK\r\n$309\r\n179769313486231569995921046774104434048386446944329178485314420765176628523124396354701868608387085564428793419425520689308708363451136055357897278026477617073498977686288394835618163294045594434929537447290627480669417384648879122776218333598953852832103282504751611691208117720159985926376802466863339536384\r\n$20\r\n18446744073709551616\r\n$20\r\n18446744073709551620\r\n$20\r\n18446744073709551618\r\n",
        "the string batch",
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// [SHARE-1, SHARE-2] firn answers `DEL`, `EXISTS` and `MSET` naming a key
/// more than once as Redis does, each holding its keys' entries through a key
/// set, which keeps one element per key: `DEL` removes and counts such a key
/// once, `EXISTS` counts a live key once for each time it is named and an
/// absent one not at all, and `MSET` keeps the last value named for a key.
/// `MGET` answers a key named twice twice, in the order named, though its key
/// set holds the keys in byte order, and nil for an absent key or one of
/// another kind; `MSETNX` keeps the last value named for a key and stores
/// nothing when any key is live, of any kind, looking its keys up in the
/// order named and stopping at the first live one, as Redis does: a key
/// expired before the command stays in place for `DBSIZE` to count when it is
/// named after that one, and is removed when named before it, though it sorts
/// after it. The expiring context, which may remove that key at any time,
/// could upset the comparison only between the first two `DBSIZE` commands,
/// outside the first `MSETNX`'s statement, a window of microseconds, and
/// cannot upset the last count. `RENAME` and `RENAMENX` naming
/// one key twice leave a live key as it is, answering OK and 0, and refuse an
/// absent one; `COPY` refuses one key named twice before it reads the key,
/// and `RENAMENX` and `COPY` without REPLACE leave a live destination alone.
/// `UNLINK` removes and counts a key named twice once, `TOUCH` counts it
/// twice. `COPY` reads its options in order, each up to a zero byte: DB takes
/// an integer of the int range, of which only 0 names firn's one database.
/// The expected replies are redis-server 7.0.15's to the same requests, a
/// server configured with one database for `COPY`'s DB.
#[cfg(target_os = "linux")]
#[test]
fn firn_answers_commands_naming_a_key_twice_as_redis_does() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    let mut batch = Vec::new();
    for request in [
        vec!["SET", "a", "1"],
        vec!["SET", "b", "2"],
        vec!["SET", "c", "3"],
        vec!["EXISTS", "c", "a", "c", "absent", "c"],
        vec!["DEL", "a", "a", "absent", "b"],
        vec!["EXISTS", "a", "b", "a"],
        vec!["MSET", "k", "1", "j", "2", "k", "3", "j", "4", "k", "5"],
        vec!["GET", "k"],
        vec!["GET", "j"],
        vec!["DBSIZE"],
        vec!["MGET", "k", "c", "k", "absent", "j", "c"],
        vec!["LPUSH", "l", "v"],
        vec!["MGET", "l", "k"],
        vec!["MSETNX", "x", "1", "y", "2", "x", "3"],
        vec!["MGET", "x", "y"],
        vec!["MSETNX", "x", "9", "z", "9"],
        vec!["EXISTS", "z"],
        vec!["MSETNX", "l", "1"],
        vec!["RENAME", "c", "c"],
        vec!["RENAMENX", "c", "c"],
        vec!["RENAME", "absent", "absent"],
        vec!["COPY", "c", "c"],
        vec!["RENAME", "c", "k"],
        vec!["MGET", "c", "k"],
        vec!["RENAMENX", "k", "j"],
        vec!["COPY", "k", "j"],
        vec!["COPY", "k", "j", "REPLACE"],
        vec!["MGET", "k", "j"],
        vec!["UNLINK", "j", "j", "absent", "x"],
        vec!["TOUCH", "k", "k", "absent", "y"],
        vec!["COPY", "k", "m", "DB", "1"],
        vec!["COPY", "k", "m", "DB", "-1"],
        vec!["COPY", "k", "m", "DB", "x"],
        vec!["COPY", "k", "m", "DB", "4294967296"],
        vec!["COPY", "k", "m", "DB"],
        vec!["COPY", "k", "m", "FOO"],
        vec!["COPY", "k", "m", "DB", "0", "DB", "1"],
        vec!["COPY", "k", "m", "replace\0x", "db\0", "0"],
        vec!["MGET", "m"],
        vec!["DBSIZE"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the batch");
    expect_replies(
        &mut client,
        b"+OK\r\n+OK\r\n+OK\r\n:4\r\n:2\r\n:0\r\n+OK\r\n$1\r\n5\r\n$1\r\n4\r\n:3\r\n*6\r\n$1\r\n5\r\n$1\r\n3\r\n$1\r\n5\r\n$-1\r\n$1\r\n4\r\n$1\r\n3\r\n:1\r\n*2\r\n$-1\r\n$1\r\n5\r\n:1\r\n*2\r\n$1\r\n3\r\n$1\r\n2\r\n:0\r\n:0\r\n:0\r\n+OK\r\n:0\r\n-ERR no such key\r\n-ERR source and destination objects are the same\r\n+OK\r\n*2\r\n$-1\r\n$1\r\n3\r\n:0\r\n:0\r\n:1\r\n*2\r\n$1\r\n3\r\n$1\r\n3\r\n:2\r\n:3\r\n-ERR DB index is out of range\r\n-ERR DB index is out of range\r\n-ERR value is not an integer or out of range\r\n-ERR value is out of range, value must between -2147483648 and 2147483647\r\n-ERR syntax error\r\n-ERR syntax error\r\n-ERR DB index is out of range\r\n:1\r\n*1\r\n$1\r\n3\r\n:4\r\n",
        "the commands naming a key twice",
    );
    let mut late = resp(&["SET", "late", "1", "PXAT", "1"]);
    late.extend(resp(&["DBSIZE"]));
    late.extend(resp(&["MSETNX", "k", "1", "late", "2"]));
    late.extend(resp(&["DBSIZE"]));
    late.extend(resp(&["MSETNX", "late", "1", "k", "2"]));
    late.extend(resp(&["DBSIZE"]));
    client
        .write_all(&late)
        .expect("send MSETNX past a live key");
    expect_replies(&mut client, b"+OK\r\n", "an expired key");
    let before = integer_reply(&mut client, "DBSIZE before MSETNX");
    assert_eq!(integer_reply(&mut client, "MSETNX past a live key"), 0);
    let after = integer_reply(&mut client, "DBSIZE after MSETNX");
    assert_eq!(
        after, before,
        "MSETNX looked up a key named after a live one"
    );
    assert_eq!(integer_reply(&mut client, "MSETNX before a live key"), 0);
    assert_eq!(
        integer_reply(&mut client, "DBSIZE after the second MSETNX"),
        4,
        "MSETNX did not look up a key named before a live one"
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn answers `CONFIG` with too few arguments, an unpaired option or several
/// parameters, and echoes client bytes in its errors, as Redis does: a zero
/// byte ends an echoed name or argument, carriage return and line feed become
/// spaces so that an error stays one line, an unknown subcommand is echoed to
/// 128 bytes and an unknown `CONFIG SET` option whole, and a carriage return a
/// malformed request holds where a dollar sign belongs is echoed as a space
/// before the connection closes. `CONFIG SET` answers the first unknown,
/// immutable or repeated name as Redis does, an alias not repeating its
/// parameter; then the first refused value, read as string2ll or memtoull reads
/// it, the latter's product wrapping modulo 2^64, with Redis's range and the
/// parameter's own name, or a save schedule as Redis splits and reads one, a
/// lone piece that starts with a zero byte being the empty schedule; and sets
/// nothing when any pair is refused. The port and address firn listens on are
/// accepted. `CONFIG RESETSTAT` succeeds. `FUNCTION FLUSH` succeeds with no
/// option, or with `ASYNC` or `SYNC` read up to a zero byte, and refuses
/// another option and two of them; `FUNCTION` alone is short of arguments, and
/// a subcommand whose name holds a zero byte is unknown. `DEBUG LOG` with one
/// message, empty or not, succeeds, its name read up to a zero byte, while
/// `LOG` without exactly one message and an unknown subcommand, its line breaks
/// echoed as spaces, are answered as Redis answers a `DEBUG` subcommand it does
/// not know. The expected replies are redis-server 7.0.15's to the same bytes,
/// its debug command enabled, a `CONFIG GET` of several parameters in
/// alphabetical order, one of the orders Redis answers in, but for the last
/// four `CONFIG SET`s, which ask for a snapshot schedule, the append-only file,
/// another address and another port: Redis would apply them, and firn refuses
/// them in Redis's form for a refused value, with its own reason.
#[cfg(target_os = "linux")]
#[test]
fn firn_answers_config_and_echoes_client_bytes_as_redis_does() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let text = port.to_string();
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    let mut batch = b"*1\r\n$6\r\nCONFIG\r\n*2\r\n$6\r\nCONFIG\r\n$3\r\nGET\r\n*3\r\n$6\r\nCONFIG\r\n$3\r\nSET\r\n$1\r\nx\r\n*5\r\n$6\r\nCONFIG\r\n$3\r\nSET\r\n$1\r\nx\r\n$1\r\ny\r\n$1\r\nz\r\n*4\r\n$6\r\nCONFIG\r\n$3\r\nSET\r\n$1\r\nx\r\n$1\r\ny\r\n*4\r\n$6\r\nCONFIG\r\n$3\r\nGET\r\n$4\r\nsave\r\n$10\r\nappendonly\r\n*5\r\n$6\r\nCONFIG\r\n$3\r\nGET\r\n$10\r\nappendonly\r\n$4\r\nsave\r\n$4\r\nsave\r\n*4\r\n$6\r\nCONFIG\r\n$3\r\nget\r\n$7\r\nnothing\r\n$4\r\nelse\r\n*3\r\n$6\r\nCONFIG\r\n$3\r\nGET\r\n$4\r\nsave\r\n*3\r\n$6\r\nCONFIG\r\n$3\r\nGET\r\n$10\r\nAPPENDONLY\r\n*3\r\n$6\r\nCONFIG\r\n$3\r\nGET\r\n$4\r\nSave\r\n*2\r\n$4\r\nGET\x00\r\n$1\r\na\r\n*3\r\n$4\r\nG\r\nT\r\n$3\r\nb\nc\r\n$3\r\nd\x00e\r\n*2\r\n$6\r\nCONFIG\r\n$4\r\nNO\nP\r\n".to_vec();
    // An unknown subcommand is echoed to 128 bytes; an unknown CONFIG SET
    // option is echoed whole, up to a zero byte.
    batch.extend_from_slice(b"*2\r\n$6\r\nCONFIG\r\n$200\r\n");
    batch.extend_from_slice(&[b'b'; 200]);
    batch.extend_from_slice(b"\r\n*4\r\n$6\r\nCONFIG\r\n$3\r\nSET\r\n$161\r\n");
    batch.extend_from_slice(&[b'c'; 150]);
    batch.push(0);
    batch.extend_from_slice(&[b'd'; 10]);
    batch.extend_from_slice(b"\r\n$1\r\nv\r\n");
    let addresses = (1..=17)
        .map(|n| n.to_string())
        .collect::<Vec<_>>()
        .join(" ");
    let other = port.checked_add(1).unwrap_or(1024).to_string();
    for request in [
        vec!["CONFIG", "SET", "databases", "16"],
        vec!["CONFIG", "SET", "nosuch", "1", "databases", "16"],
        vec!["CONFIG", "SET", "Databases", "16", "nosuch", "1"],
        vec!["CONFIG", "SET", "timeout", "0", "TIMEOUT", "1"],
        vec![
            "CONFIG",
            "SET",
            "hash-max-ziplist-entries",
            "1",
            "hash-max-listpack-entries",
            "2",
        ],
        vec!["CONFIG", "GET", "hash-max-ziplist-entries"],
        vec!["CONFIG", "SET", "TIMEOUT", "-1"],
        vec!["CONFIG", "SET", "timeout", "007"],
        vec!["CONFIG", "SET", "hash-max-listpack-entries", "-1"],
        vec!["CONFIG", "SET", "list-max-ziplist-size", "-2147483649"],
        vec!["CONFIG", "SET", "list-compress-depth", "-1"],
        vec!["CONFIG", "SET", "set-max-intset-entries", "-1"],
        vec!["CONFIG", "SET", "stream-node-max-entries", "-1"],
        vec!["CONFIG", "SET", "zset-max-listpack-entries", "-1"],
        vec![
            "CONFIG",
            "SET",
            "zset-max-ziplist-value",
            "1kb",
            "zset-max-listpack-entries",
            "7",
        ],
        vec!["CONFIG", "SET", "hash-max-listpack-value", "12\0kb"],
        vec![
            "CONFIG",
            "SET",
            "stream-node-max-bytes",
            "18014398509481984kb",
        ],
        vec![
            "CONFIG",
            "GET",
            "zset-max-listpack-value",
            "hash-max-listpack-value",
            "stream-node-max-bytes",
        ],
        vec![
            "CONFIG",
            "SET",
            "stream-node-max-bytes",
            "20000000000000000000",
        ],
        vec!["CONFIG", "SET", "stream-node-max-bytes", "5 kb"],
        vec!["CONFIG", "SET", "appendonly", "maybe"],
        vec!["CONFIG", "SET", "appendonly", "No\0x"],
        vec!["CONFIG", "SET", "save", "1 2 3"],
        vec!["CONFIG", "SET", "save", ""],
        vec!["CONFIG", "SET", "save", "\0zz"],
        vec!["CONFIG", "SET", "save", "\0 1"],
        vec!["CONFIG", "SET", "bind", addresses.as_str()],
        vec!["CONFIG", "SET", "timeout", "9", "port", "70000"],
        vec!["CONFIG", "SET", "port", "70000", "timeout", "abc"],
        vec!["CONFIG", "SET", "appendonly", "yes", "timeout", "abc"],
        vec!["CONFIG", "SET", "port", text.as_str(), "bind", "127.0.0.1"],
        vec!["CONFIG", "GET", "timeout"],
        vec!["CONFIG", "RESETSTAT"],
        vec!["CONFIG", "RESETSTAT", "x"],
        vec!["CONFIG", "SET", "save", "3600 1"],
        vec!["CONFIG", "SET", "appendonly", "yes"],
        vec!["CONFIG", "SET", "timeout", "5", "bind", "0.0.0.0"],
        vec!["CONFIG", "SET", "port", other.as_str()],
        vec!["CONFIG", "GET", "timeout"],
        vec!["FUNCTION"],
        vec!["FUNCTION", "FLUSH"],
        vec!["function", "flush", "async"],
        vec!["FUNCTION", "FLUSH", "SYNC\0x"],
        vec!["FUNCTION", "FLUSH", "x"],
        vec!["FUNCTION", "FLUSH", "a", "b"],
        vec!["FUNCTION", "flush\0"],
        vec!["DEBUG"],
        vec!["DEBUG", "LOG", "a message"],
        vec!["debug", "log\0x", ""],
        vec!["DEBUG", "LOG"],
        vec!["DEBUG", "LOG", "a", "b"],
        vec!["DEBUG", "NO\r\nPE"],
    ] {
        batch.extend(resp(&request));
    }
    batch.extend_from_slice(b"*1\r\n\r\n");
    client.write_all(&batch).expect("send the batch");
    let mut expected = b"-ERR wrong number of arguments for 'config' command\r\n-ERR wrong number of arguments for 'config|get' command\r\n-ERR wrong number of arguments for 'config|set' command\r\n-ERR syntax error\r\n-ERR Unknown option or number of arguments for CONFIG SET - 'x'\r\n*4\r\n$10\r\nappendonly\r\n$2\r\nno\r\n$4\r\nsave\r\n$0\r\n\r\n*4\r\n$10\r\nappendonly\r\n$2\r\nno\r\n$4\r\nsave\r\n$0\r\n\r\n*0\r\n*2\r\n$4\r\nsave\r\n$0\r\n\r\n*2\r\n$10\r\nAPPENDONLY\r\n$2\r\nno\r\n*2\r\n$4\r\nSave\r\n$0\r\n\r\n-ERR unknown command 'GET', with args beginning with: 'a' \r\n-ERR unknown command 'G  T', with args beginning with: 'b c' 'd' \r\n-ERR unknown subcommand 'NO P'. Try CONFIG HELP.\r\n".to_vec();
    expected.extend_from_slice(b"-ERR unknown subcommand '");
    expected.extend_from_slice(&[b'b'; 128]);
    expected.extend_from_slice(
        b"'. Try CONFIG HELP.\r\n-ERR Unknown option or number of arguments for CONFIG SET - '",
    );
    expected.extend_from_slice(&[b'c'; 150]);
    expected.extend_from_slice(b"'\r\n");
    let failed = "-ERR CONFIG SET failed (possibly related to argument";
    let wide = "9223372036854775807";
    expected.extend(
        format!(
            "{failed} 'databases') - can't set immutable config\r\n\
             -ERR Unknown option or number of arguments for CONFIG SET - 'nosuch'\r\n\
             {failed} 'Databases') - can't set immutable config\r\n\
             {failed} 'TIMEOUT') - duplicate parameter\r\n\
             +OK\r\n*2\r\n$24\r\nhash-max-ziplist-entries\r\n$1\r\n2\r\n\
             {failed} 'timeout') - argument must be between 0 and 2147483647 inclusive\r\n\
             {failed} 'timeout') - argument couldn't be parsed into an integer\r\n\
             {failed} 'hash-max-listpack-entries') - argument must be between 0 and {wide} inclusive\r\n\
             {failed} 'list-max-ziplist-size') - argument must be between -2147483648 and 2147483647 inclusive\r\n\
             {failed} 'list-compress-depth') - argument must be between 0 and 2147483647 inclusive\r\n\
             {failed} 'set-max-intset-entries') - argument must be between 0 and {wide} inclusive\r\n\
             {failed} 'stream-node-max-entries') - argument must be between 0 and {wide} inclusive\r\n\
             {failed} 'zset-max-listpack-entries') - argument must be between 0 and {wide} inclusive\r\n\
             +OK\r\n+OK\r\n+OK\r\n\
             *6\r\n$23\r\nhash-max-listpack-value\r\n$2\r\n12\r\n$21\r\nstream-node-max-bytes\r\n$1\r\n0\r\n$23\r\nzset-max-listpack-value\r\n$4\r\n1024\r\n\
             {failed} 'stream-node-max-bytes') - argument must be between 0 and {wide} inclusive\r\n\
             {failed} 'stream-node-max-bytes') - argument must be a memory value\r\n\
             {failed} 'appendonly') - argument must be 'yes' or 'no'\r\n\
             +OK\r\n\
             {failed} 'save') - Invalid save parameters\r\n\
             +OK\r\n\
             +OK\r\n\
             {failed} 'save') - Invalid save parameters\r\n\
             {failed} 'bind') - Too many bind addresses specified.\r\n\
             {failed} 'port') - argument must be between 0 and 65535 inclusive\r\n\
             {failed} 'port') - argument must be between 0 and 65535 inclusive\r\n\
             {failed} 'timeout') - argument couldn't be parsed into an integer\r\n\
             +OK\r\n\
             *2\r\n$7\r\ntimeout\r\n$1\r\n0\r\n\
             +OK\r\n\
             -ERR wrong number of arguments for 'config|resetstat' command\r\n\
             {failed} 'save') - firn saves no snapshot\r\n\
             {failed} 'appendonly') - firn cannot change it while running\r\n\
             {failed} 'bind') - firn cannot change it while running\r\n\
             {failed} 'port') - firn cannot change it while running\r\n\
             *2\r\n$7\r\ntimeout\r\n$1\r\n0\r\n"
        )
        .bytes(),
    );
    expected.extend_from_slice(b"-ERR wrong number of arguments for 'function' command\r\n+OK\r\n+OK\r\n+OK\r\n-ERR FUNCTION FLUSH only supports SYNC|ASYNC option\r\n-ERR unknown subcommand or wrong number of arguments for 'FLUSH'. Try FUNCTION HELP.\r\n-ERR unknown subcommand 'flush'. Try FUNCTION HELP.\r\n");
    expected.extend_from_slice(b"-ERR wrong number of arguments for 'debug' command\r\n+OK\r\n+OK\r\n-ERR unknown subcommand or wrong number of arguments for 'LOG'. Try DEBUG HELP.\r\n-ERR unknown subcommand or wrong number of arguments for 'LOG'. Try DEBUG HELP.\r\n-ERR unknown subcommand or wrong number of arguments for 'NO  PE'. Try DEBUG HELP.\r\n");
    expected.extend_from_slice(b"-ERR Protocol error: expected '$', got ' '\r\n");
    expect_replies(&mut client, &expected, "the CONFIG and echo batch");
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn reads a request larger than its first input window and writes a reply
/// larger than its first reply window: a 100,000-byte value set in one command
/// reads back whole, and a range of 2,000 list elements, a reply of more than
/// 16,384 bytes, arrives whole and in order.
#[cfg(target_os = "linux")]
#[test]
fn firn_carries_requests_and_replies_larger_than_its_windows() {
    const ELEMENTS: usize = 2_000;
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    let value = (0..100_000)
        .map(|index| char::from(b'a' + (index % 26) as u8))
        .collect::<String>();
    client
        .write_all(&resp(&["SET", "big", &value]))
        .expect("send a large value");
    client
        .write_all(&resp(&["GET", "big"]))
        .expect("read it back");
    let mut expected = b"+OK\r\n".to_vec();
    expected.extend_from_slice(format!("${}\r\n{value}\r\n", value.len()).as_bytes());
    expect_replies(&mut client, &expected, "the large value");
    let elements = (0..ELEMENTS)
        .map(|index| format!("element-{index:05}"))
        .collect::<Vec<_>>();
    let mut push = vec!["RPUSH", "many"];
    push.extend(elements.iter().map(String::as_str));
    client.write_all(&resp(&push)).expect("push the elements");
    client
        .write_all(&resp(&["LRANGE", "many", "0", "-1"]))
        .expect("range every element");
    let mut expected = format!(":{ELEMENTS}\r\n*{ELEMENTS}\r\n").into_bytes();
    for element in &elements {
        expected.extend_from_slice(format!("${}\r\n{element}\r\n", element.len()).as_bytes());
    }
    assert!(expected.len() > 16_384);
    expect_replies(&mut client, &expected, "the large range");
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn replays the value types from its append-only file: after a restart a
/// list keeps the elements its pushes and pops left, a hash its field, a
/// sorted set the member ZPOPMIN left at its score, and a member added at 0.1
/// keeps the double nearest 0.1, which the replay reads again from the score's
/// text as the command read it. The 25 of 50 members SPOP
/// removed stay removed, since the file records the pop as the SREM of the
/// members it chose, as Redis records it; a replay that popped at random, from
/// a generator seeded by the clock at each start, would almost surely remove
/// others. A string set before FLUSHALL and a list pushed before FLUSHDB stay
/// absent, since the file records both commands, and FUNCTION FLUSH after
/// them, as Redis does, and a FLUSHALL of the keyspace still empty before
/// them: the file's first bytes are those redis-server 7.0.15 appends for the
/// same requests, the SELECT it writes first aside. A key the expiring context
/// removed is recorded as removed, as Redis propagates it, so a `SET` with NX
/// that found it absent holds its value after the restart, where a replay
/// keeping the expired key would refuse it. INFO reports the file as kept;
/// CONFIG SET appendonly yes, the file firn keeps, succeeds, and no is refused
/// in Redis's form for a refused value with firn's own reason, where Redis
/// would stop its file.
#[cfg(target_os = "linux")]
#[test]
fn firn_replays_the_value_types_from_its_append_only_file() {
    let program = firn();
    let name = "replay-types.aof";
    let child = program.spawn_on_route(true, &[b"0", b"1", name.as_bytes()]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the first client's waits");
    let members = (0..50)
        .map(|index| format!("m{index:02}"))
        .collect::<Vec<_>>();
    let mut add = vec!["SADD", "s"];
    add.extend(members.iter().map(String::as_str));
    let mut batch = Vec::new();
    for request in [
        vec!["FLUSHALL"],
        vec!["SET", "flushed", "v"],
        vec!["FLUSHALL"],
        vec!["RPUSH", "flushed-list", "a"],
        vec!["FLUSHDB", "ASYNC"],
        vec!["FUNCTION", "FLUSH", "ASYNC"],
        vec!["RPUSH", "l", "a", "b", "c"],
        vec!["LPOP", "l"],
        vec!["HSET", "h", "f", "v"],
        vec!["ZADD", "z", "1", "a", "2", "b"],
        vec!["ZPOPMIN", "z"],
        vec!["ZADD", "f", "0.1", "m"],
        add,
        vec!["SET", "lapse", "old", "PX", "1"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the changes");
    expect_replies(
        &mut client,
        b"+OK\r\n+OK\r\n+OK\r\n:1\r\n+OK\r\n+OK\r\n:3\r\n$1\r\na\r\n:1\r\n:2\r\n*2\r\n$1\r\na\r\n$1\r\n1\r\n:1\r\n:50\r\n+OK\r\n",
        "the first run's changes",
    );
    client
        .write_all(&resp(&["SPOP", "s", "25"]))
        .expect("pop 25 members");
    assert_eq!(
        reply_line(&mut client, "the popped members' header"),
        "*25\r\n"
    );
    let mut popped = Vec::new();
    for _ in 0..25 {
        assert_eq!(
            reply_line(&mut client, "a popped member's header"),
            "$3\r\n"
        );
        let member = reply_line(&mut client, "a popped member");
        let member = member.trim_end().to_owned();
        assert!(members.contains(&member), "{member}");
        assert!(!popped.contains(&member), "{member} popped twice");
        popped.push(member);
    }
    // The expiring context, which wakes every 100 milliseconds, removes the
    // key set with PX 1 before this SET finds it absent.
    std::thread::sleep(Duration::from_millis(250));
    client
        .write_all(&resp(&["SET", "lapse", "new", "NX"]))
        .expect("set the expired key again");
    expect_replies(&mut client, b"+OK\r\n", "the key set again");
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0, "the first run");
    let file = std::fs::read(program.working_directory().join(name)).expect("read the file");
    let head: &[u8] = b"*1\r\n$8\r\nFLUSHALL\r\n*3\r\n$3\r\nSET\r\n$7\r\nflushed\r\n$1\r\nv\r\n*1\r\n$8\r\nFLUSHALL\r\n*3\r\n$5\r\nRPUSH\r\n$12\r\nflushed-list\r\n$1\r\na\r\n*2\r\n$7\r\nFLUSHDB\r\n$5\r\nASYNC\r\n*3\r\n$8\r\nFUNCTION\r\n$5\r\nFLUSH\r\n$5\r\nASYNC\r\n";
    assert_eq!(
        String::from_utf8_lossy(&file[..head.len().min(file.len())]),
        String::from_utf8_lossy(head),
        "the file's first commands"
    );
    let child = program.spawn_on_route(true, &[b"0", b"1", name.as_bytes()]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the second client's waits");
    let mut remove = vec!["SREM", "s"];
    remove.extend(popped.iter().map(String::as_str));
    let mut batch = Vec::new();
    for request in [
        vec!["LRANGE", "l", "0", "-1"],
        vec!["HGET", "h", "f"],
        vec!["ZCARD", "z"],
        vec!["ZSCORE", "z", "b"],
        vec!["ZSCORE", "f", "m"],
        vec!["SCARD", "s"],
        remove,
        vec!["EXISTS", "flushed", "flushed-list"],
        vec!["GET", "lapse"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("read the replayed values");
    expect_replies(
        &mut client,
        b"*2\r\n$1\r\nb\r\n$1\r\nc\r\n$1\r\nv\r\n:1\r\n$1\r\n2\r\n$19\r\n0.10000000000000001\r\n:25\r\n:0\r\n:0\r\n$3\r\nnew\r\n",
        "the replayed values",
    );
    let mut batch = resp(&["CONFIG", "SET", "appendonly", "yes"]);
    batch.extend(resp(&["CONFIG", "SET", "appendonly", "no"]));
    batch.extend(resp(&["INFO", "persistence"]));
    client
        .write_all(&batch)
        .expect("ask for the file and whether it is kept");
    expect_replies(
        &mut client,
        b"+OK\r\n-ERR CONFIG SET failed (possibly related to argument 'appendonly') - firn cannot change it while running\r\n",
        "CONFIG SET appendonly with the file kept",
    );
    let info = bulk_reply(&mut client, "INFO persistence");
    assert_eq!(info_field(&info, "aof_enabled").as_deref(), Some("1"));
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0, "the second run");
}

/// firn replays list updates and moves and set moves and algebra stores from
/// its append-only file. After a restart, the lists retain their elements and
/// the stored sets retain the membership produced before the restart.
#[cfg(target_os = "linux")]
#[test]
fn firn_replays_the_value_types_from_its_append_only_file_with_lists_and_sets() {
    let program = firn();
    let name = "replay-list-set-types.aof";
    let child = program.spawn_on_route(true, &[b"0", b"1", name.as_bytes()]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the first client's waits");
    let mut batch = Vec::new();
    for request in [
        vec!["RPUSH", "k", "a", "b", "c", "d", "e", "f"],
        vec!["LSET", "k", "0", "A"],
        vec!["LREM", "k", "1", "c"],
        vec!["LTRIM", "k", "0", "3"],
        vec!["LINSERT", "k", "AFTER", "A", "x"],
        vec!["LPUSHX", "k", "p"],
        vec!["RPUSHX", "k", "q"],
        vec!["LMOVE", "k", "k2", "RIGHT", "LEFT"],
        vec!["RPOPLPUSH", "k", "k2"],
        vec!["LPOP", "k", "1"],
        vec!["SADD", "t1", "a", "b", "c"],
        vec!["SADD", "t2", "b", "c", "d"],
        vec!["SMOVE", "t1", "t3", "a"],
        vec!["SINTERSTORE", "ti", "t1", "t2"],
        vec!["SUNIONSTORE", "tu", "t1", "t2"],
        vec!["SDIFFSTORE", "td", "t2", "t1"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the changes");
    expect_replies(
        &mut client,
        b":6\r\n+OK\r\n:1\r\n+OK\r\n:5\r\n:6\r\n:7\r\n$1\r\nq\r\n$1\r\ne\r\n*1\r\n$1\r\np\r\n:3\r\n:3\r\n:1\r\n:2\r\n:3\r\n:1\r\n",
        "the first run's changes",
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0, "the first run");
    let child = program.spawn_on_route(true, &[b"0", b"1", name.as_bytes()]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the second client's waits");
    let mut batch = Vec::new();
    for request in [
        vec!["LRANGE", "k", "0", "-1"],
        vec!["LRANGE", "k2", "0", "-1"],
        vec!["SCARD", "t1"],
        vec!["SMEMBERS", "t3"],
        vec!["SMISMEMBER", "ti", "b", "c", "d"],
        vec!["SMISMEMBER", "tu", "b", "c", "d"],
        vec!["SMEMBERS", "td"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("read the replayed values");
    expect_replies(
        &mut client,
        b"*4\r\n$1\r\nA\r\n$1\r\nx\r\n$1\r\nb\r\n$1\r\nd\r\n*2\r\n$1\r\ne\r\n$1\r\nq\r\n:2\r\n*1\r\n$1\r\na\r\n*3\r\n:1\r\n:1\r\n:0\r\n*3\r\n:1\r\n:1\r\n:1\r\n*1\r\n$1\r\nd\r\n",
        "the replayed values",
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0, "the second run");
}

/// Reads until the server closes the connection, failing on anything it sends
/// first.
#[cfg(target_os = "linux")]
fn expect_closed(stream: &mut TcpStream, what: &str) {
    let mut rest = Vec::new();
    stream
        .read_to_end(&mut rest)
        .unwrap_or_else(|error| panic!("{what}: the connection stayed open: {error}"));
    assert!(
        rest.is_empty(),
        "{what}: {:?}",
        String::from_utf8_lossy(&rest)
    );
}

/// Fails when the server sends anything within a third of a second.
#[cfg(target_os = "linux")]
fn expect_silence(stream: &mut TcpStream, what: &str) {
    expect_silence_for(stream, Duration::from_millis(300), what);
}

/// Fails when the server sends anything, or closes the connection, within the
/// wait.
#[cfg(target_os = "linux")]
fn expect_silence_for(stream: &mut TcpStream, wait: Duration, what: &str) {
    stream
        .set_read_timeout(Some(wait))
        .expect("bound the wait for silence");
    let mut byte = [0_u8; 1];
    match retry_interrupted(|| stream.read(&mut byte)) {
        Err(error)
            if matches!(
                error.kind(),
                std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut
            ) => {}
        other => panic!("{what}: expected no reply, got {other:?} {byte:?}"),
    }
    stream
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("restore the reply wait");
}

/// firn splits an inline command as Redis's sdssplitargs splits one: double
/// quotes in which \n, \r, \t, \b, \a, \\, \" and \xHH stand for their bytes,
/// a backslash before any other byte for that byte and an incomplete \x for x;
/// single quotes in which only \' stands for a quote; a quote opening in the
/// middle of an argument; a vertical tab that separates arguments only before
/// an argument starts; an empty quoted argument; and a quoted command name,
/// the decoded arguments echoed by an unknown command's error. A closing quote
/// followed by anything but white space is an unbalanced quote, answered with
/// Redis's error before the connection closes, the PING after it unanswered,
/// and so is a double or single quote the line leaves open. The expected bytes
/// are redis-server 7.0.15's for the same bytes.
#[cfg(target_os = "linux")]
#[test]
fn firn_splits_quoted_inline_arguments_as_redis_does() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"3"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .write_all(b"ECHO \"hello world\"\r\nECHO \"a\\nb\\r\\t\\b\\a\\\\\\\"\\x41\\x4a\\xzz\\q\"\r\nECHO 'it\\'s'\r\nECHO 'a\\nb'\r\nECHO a\"b c\"\r\nECHO a\x0bb\r\nECHO \x0ba\r\nECHO \"a\"\x0bb\r\nECHO \"\"\r\n\"ECHO\" x\r\nECHO \"\\x4\"\r\nNOPE \"a b\" 'c\\'d' e\r\nECHO \"abc\"x\r\nPING\r\n")
        .expect("send the inline batch");
    expect_replies(
        &mut client,
        b"$11\r\nhello world\r\n$15\r\na\nb\r\t\x08\x07\\\"AJxzzq\r\n$4\r\nit's\r\n$4\r\na\\nb\r\n$4\r\nab c\r\n$3\r\na\x0bb\r\n$1\r\na\r\n-ERR wrong number of arguments for 'echo' command\r\n$0\r\n\r\n$1\r\nx\r\n$2\r\nx4\r\n-ERR unknown command 'NOPE', with args beginning with: 'a b' 'c'd' 'e' \r\n-ERR Protocol error: unbalanced quotes in request\r\n",
        "the inline batch",
    );
    expect_closed(&mut client, "after the unbalanced quote");
    drop(client);
    for line in [
        &b"ECHO \"abc\r\nPING\r\n"[..],
        &b"ECHO 'abc\r\nPING\r\n"[..],
    ] {
        let what = format!("{:?}", String::from_utf8_lossy(line));
        let mut client = connect_when_ready(port);
        client.write_all(line).expect("send a quote left open");
        expect_replies(
            &mut client,
            b"-ERR Protocol error: unbalanced quotes in request\r\n",
            &what,
        );
        expect_closed(&mut client, &what);
    }
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn reads a request's count and length lines as Redis 7.0 reads them. A
/// carriage return ends a line whatever byte follows it, which is skipped
/// unread; a negative count is skipped; and an array of 2,147,483,647
/// elements is a request still arriving, the most Redis takes, while
/// 2,147,483,648 elements, a count that is not a number, a negative length
/// and a count or length with a leading zero are malformed and close the
/// connection. A zero byte before a line's carriage return, its marker byte
/// among them, leaves the line incomplete, because Redis finds the
/// carriage return with strchr: with 65,536 bytes held from the line's first
/// byte the connection waits, and one more byte is answered as a count, or a
/// length, line too big before the connection closes. The expected bytes are
/// redis-server 7.0.15's.
#[cfg(target_os = "linux")]
#[test]
fn firn_reads_count_and_length_lines_as_redis_does() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"9"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .write_all(b"*1\r\n$4\rXPING\r\n*1\rX$4\r\nPING\r\n*-1\r\n*2147483647\r\n")
        .expect("send lines of every shape");
    expect_replies(&mut client, b"+PONG\r\n+PONG\r\n", "the lines' shapes");
    expect_silence(&mut client, "an array of 2,147,483,647 elements");
    drop(client);
    for (line, error) in [
        (
            &b"*2147483648\r\n"[..],
            &b"-ERR Protocol error: invalid multibulk length\r\n"[..],
        ),
        (
            &b"*-abc\r\n"[..],
            &b"-ERR Protocol error: invalid multibulk length\r\n"[..],
        ),
        (
            &b"*1\r\n$-1\r\n"[..],
            &b"-ERR Protocol error: invalid bulk length\r\n"[..],
        ),
        (
            &b"*01\r\n"[..],
            &b"-ERR Protocol error: invalid multibulk length\r\n"[..],
        ),
        (
            &b"*1\r\n$04\r\n"[..],
            &b"-ERR Protocol error: invalid bulk length\r\n"[..],
        ),
    ] {
        let what = format!("{:?}", String::from_utf8_lossy(line));
        let mut client = connect_when_ready(port);
        client.write_all(line).expect("send a malformed line");
        expect_replies(&mut client, error, &what);
        expect_closed(&mut client, &what);
    }
    for (head, error) in [
        (
            &b"*1\x00\r\n"[..],
            &b"-ERR Protocol error: too big mbulk count string\r\n"[..],
        ),
        (
            &b"*1\r\n$4\x00\r\n"[..],
            &b"-ERR Protocol error: too big bulk count string\r\n"[..],
        ),
        (
            &b"*1\r\n\x004\r\n"[..],
            &b"-ERR Protocol error: too big bulk count string\r\n"[..],
        ),
    ] {
        let what = format!("a zero byte in {:?}", String::from_utf8_lossy(head));
        let line_start = if head.starts_with(b"*1\r\n") { 4 } else { 0 };
        let mut client = connect_when_ready(port);
        let mut held = head.to_vec();
        held.resize(line_start + 65_536, b'x');
        client
            .write_all(&held)
            .expect("send 65,536 bytes from the line");
        expect_silence(&mut client, &what);
        client.write_all(b"x").expect("send one byte more");
        expect_replies(&mut client, error, &what);
        expect_closed(&mut client, &what);
    }
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn answers CONFIG GET for the parameters it reports as Redis 7.0 does,
/// matching an argument that holds [, * or ? as Redis's stringmatchlen
/// matches a pattern, in either case: * reaches all 22, the encoding
/// parameters and their aliases among them, each with Redis's default; an
/// argument naming a parameter and a pattern reaching it answer it once,
/// spelled as the first argument spells it; a class with a range, ? and a
/// negated class match; the range [Z-a] holds nothing, because Redis swaps a
/// reversed range's bounds before folding their case; a backslash outside a
/// class folds case and inside one does not; a pattern stops at a zero byte;
/// and an argument with none of the three bytes is a name, \Port among them.
/// The options --timeout and --appendfilename set the values reported. Every
/// reply holds what redis-server 7.0.15 answers for these parameters with the
/// same settings, in alphabetical order, one of the orders Redis answers in.
#[cfg(target_os = "linux")]
#[test]
fn firn_matches_config_get_patterns_as_redis_does() {
    let program = firn();
    let child = program.spawn_on_route(
        true,
        &[
            b"--port",
            b"0",
            b"--clients",
            b"1",
            b"--timeout",
            b"7",
            b"--appendfilename",
            b"patterns.aof",
        ],
    );
    let port = reported_port(&child);
    let text = port.to_string();
    let mut client = connect_when_ready(port);
    let mut batch = Vec::new();
    for request in [
        vec!["CONFIG", "GET", "*"],
        vec!["CONFIG", "GET", "a*"],
        vec!["CONFIG", "GET", "APPENDONLY", "a*"],
        vec!["CONFIG", "GET", "[b-d]*"],
        vec!["CONFIG", "GET", "p?rt"],
        vec!["CONFIG", "GET", "*o*t"],
        vec!["CONFIG", "GET", "[^a-r]*"],
        vec!["CONFIG", "GET", "[Z-a]*"],
        vec!["CONFIG", "GET", "\\Port"],
        vec!["CONFIG", "GET", "\\Port*"],
        vec!["CONFIG", "GET", "[\\P]ort"],
        vec!["CONFIG", "GET", "s*\0x"],
        vec!["CONFIG", "GET", "maxmemory"],
        vec!["CONFIG", "GET", "save", "SAVE", "s*"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the patterns");
    let port_field = format!("$4\r\nport\r\n${}\r\n{text}\r\n", text.len());
    let hash_and_list = "$25\r\nhash-max-listpack-entries\r\n$3\r\n512\r\n$23\r\nhash-max-listpack-value\r\n$2\r\n64\r\n$24\r\nhash-max-ziplist-entries\r\n$3\r\n512\r\n$22\r\nhash-max-ziplist-value\r\n$2\r\n64\r\n$19\r\nlist-compress-depth\r\n$1\r\n0\r\n$22\r\nlist-max-listpack-size\r\n$2\r\n-2\r\n$21\r\nlist-max-ziplist-size\r\n$2\r\n-2\r\n";
    let s_fields = "$4\r\nsave\r\n$0\r\n\r\n$22\r\nset-max-intset-entries\r\n$3\r\n512\r\n$21\r\nstream-node-max-bytes\r\n$4\r\n4096\r\n$23\r\nstream-node-max-entries\r\n$3\r\n100\r\n";
    let zset_fields = "$25\r\nzset-max-listpack-entries\r\n$3\r\n128\r\n$23\r\nzset-max-listpack-value\r\n$2\r\n64\r\n$24\r\nzset-max-ziplist-entries\r\n$3\r\n128\r\n$22\r\nzset-max-ziplist-value\r\n$2\r\n64\r\n";
    let expected = format!(
        "*44\r\n$14\r\nappendfilename\r\n$12\r\npatterns.aof\r\n$10\r\nappendonly\r\n$2\r\nno\r\n$4\r\nbind\r\n$9\r\n127.0.0.1\r\n$9\r\ndatabases\r\n$1\r\n1\r\n{hash_and_list}{port_field}$11\r\nrequirepass\r\n$0\r\n\r\n{s_fields}$7\r\ntimeout\r\n$1\r\n7\r\n{zset_fields}\
         *4\r\n$14\r\nappendfilename\r\n$12\r\npatterns.aof\r\n$10\r\nappendonly\r\n$2\r\nno\r\n\
         *4\r\n$14\r\nappendfilename\r\n$12\r\npatterns.aof\r\n$10\r\nAPPENDONLY\r\n$2\r\nno\r\n\
         *4\r\n$4\r\nbind\r\n$9\r\n127.0.0.1\r\n$9\r\ndatabases\r\n$1\r\n1\r\n\
         *2\r\n{port_field}\
         *4\r\n{port_field}$7\r\ntimeout\r\n$1\r\n7\r\n\
         *18\r\n{s_fields}$7\r\ntimeout\r\n$1\r\n7\r\n{zset_fields}\
         *0\r\n\
         *0\r\n\
         *2\r\n{port_field}\
         *0\r\n\
         *8\r\n{s_fields}\
         *0\r\n\
         *8\r\n{s_fields}"
    );
    expect_replies(&mut client, expected.as_bytes(), "the patterns");
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn takes options by name, in either case, a later value replacing an
/// earlier one: with --bind 127.0.0.2 it listens on that address, so a
/// connection to 127.0.0.1 on the same port is refused, and CONFIG GET
/// reports the address, the port the last --port named, the append-only file
/// --appendonly yes turned on under the name --appendfilename gave, and the
/// idle limit --timeout set. An unknown option, an option without its value, a
/// port past 65,535, an address that is not one, an --appendonly other than
/// yes or no, an idle limit past 2,147,483,647 seconds, an empty file name, a
/// fifth argument by position and an argument by position after one by name
/// each stop firn with status 1 before it listens.
#[cfg(target_os = "linux")]
#[test]
fn firn_listens_where_its_options_by_name_say() {
    let program = firn();
    let child = program.spawn_on_route(
        true,
        &[
            b"--port",
            b"1",
            b"--bind",
            b"127.0.0.2",
            b"--PORT",
            b"0",
            b"--Clients",
            b"1",
            b"--appendonly",
            b"yes",
            b"--appendfilename",
            b"options.aof",
            b"--timeout",
            b"9",
        ],
    );
    let port = reported_port(&child);
    let text = port.to_string();
    let mut client = connect_to_when_ready(SocketAddr::from(([127, 0, 0, 2], port)));
    let loopback = SocketAddr::from(([127, 0, 0, 1], port));
    assert!(
        TcpStream::connect_timeout(&loopback, Duration::from_millis(500)).is_err(),
        "firn listens on 127.0.0.1 too"
    );
    let mut batch = resp(&["PING"]);
    batch.extend(resp(&[
        "CONFIG",
        "GET",
        "bind",
        "port",
        "appendonly",
        "appendfilename",
        "timeout",
    ]));
    client.write_all(&batch).expect("ask where firn listens");
    expect_replies(
        &mut client,
        format!(
            "+PONG\r\n*10\r\n$14\r\nappendfilename\r\n$11\r\noptions.aof\r\n$10\r\nappendonly\r\n$3\r\nyes\r\n$4\r\nbind\r\n$9\r\n127.0.0.2\r\n$4\r\nport\r\n${}\r\n{text}\r\n$7\r\ntimeout\r\n$1\r\n9\r\n",
            text.len()
        )
        .as_bytes(),
        "the options' values",
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
    let refused: [&[&[u8]]; 9] = [
        &[b"--nosuch", b"1"],
        &[b"--port"],
        &[b"--port", b"65536"],
        &[b"--bind", b"127.0.0"],
        &[b"--appendonly", b"maybe"],
        &[b"--timeout", b"2147483648"],
        &[b"--appendfilename", b""],
        &[b"6379", b"0", b"-", b"0", b"5"],
        &[b"--port", b"6379", b"0"],
    ];
    for arguments in refused {
        let child = program.spawn_on_route(true, arguments);
        let (status, _) = finished(child);
        assert_eq!(status, 1, "{arguments:?}");
    }
}

/// A restarted firn listens on the port its first run reported while the
/// connection that run closed waits out TIME_WAIT there, as Redis does, which takes SO_REUSEADDR
/// on the runtime's listening socket: the first run answers QUIT with OK and
/// closes the connection itself, leaving the server's side of it in TIME_WAIT
/// on the port, and a second run started at once on the same port accepts a
/// client and answers it. Without the option the second run's listen fails
/// and firn stops with status 3. The option still refuses a listen of an
/// address and port another socket listens on: a third run started while the
/// second listens stops with status 3.
#[cfg(target_os = "linux")]
#[test]
fn firn_listens_again_on_its_port_after_a_restart() {
    let program = firn();
    for native_ring in [true, false] {
        let what = format!("native ring: {native_ring}");
        let child = program.spawn_on_route(native_ring, &[b"0", b"1"]);
        let port = reported_port(&child);
        let text = port.to_string();
        let mut client = connect_when_ready(port);
        client.write_all(&resp(&["QUIT"])).expect("send QUIT");
        expect_replies(&mut client, b"+OK\r\n", &what);
        expect_closed(&mut client, &what);
        drop(client);
        let (status, _) = finished(child);
        assert_eq!(status, 0, "{what}: the first run");
        let child = program.spawn_on_route(native_ring, &[text.as_bytes(), b"2"]);
        let mut client = connect_when_ready(port);
        let third = program.spawn_on_route(native_ring, &[text.as_bytes(), b"1"]);
        let (status, third_output) = finished(third);
        assert_eq!(
            status, 3,
            "{what}: a third run on a port the second listens on"
        );
        assert!(
            third_output.is_empty(),
            "{what}: a run whose listen failed reports no port: {third_output:?}"
        );
        client.write_all(&resp(&["PING"])).expect("send a ping");
        expect_replies(&mut client, b"+PONG\r\n", &what);
        drop(client);
        drop(connect_when_ready(port));
        let (status, _) = finished(child);
        assert_eq!(status, 0, "{what}: the second run");
    }
}

/// firn requires the password --requirepass names as Redis does. A connection
/// that has not authenticated is answered NOAUTH for every command but AUTH,
/// HELLO and QUIT, after an unknown command or subcommand or a count outside
/// the command table's arity is answered as such; MSET/MSETNX pair counts and
/// LPOP/RPOP maximum counts are checked only after authentication; a wrong
/// password, one of the right length among them, the user default with a wrong one and another user are answered
/// WRONGPASS and leave it locked; the password
/// unlocks it, and a wrong one afterwards leaves it unlocked. HELLO with AUTH
/// unlocks a connection too and answers with its id. While locked, an array of
/// more than 10 elements or a bulk string of more than 16,384 bytes is a
/// protocol error that closes the connection, and once unlocked an array of
/// 11 elements is a command. CONFIG SET requirepass changes the password: the
/// connection that changed it stays authenticated, a new one is refused the
/// old password, and removing the password lets that one in at once, but only
/// until a password is set again, since it has not authenticated, as Redis's
/// flag of authentication has it; AUTH as the user default while no password
/// is set authenticates it, so that a password set afterwards leaves it in.
/// A connection accepted while no password is set has authenticated too, and
/// stays in once it sets one. The expected bytes are redis-server 7.0.15's
/// with the same password, the connection's id aside.
#[cfg(target_os = "linux")]
#[test]
fn firn_requires_its_password_as_redis_does() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"7", b"--requirepass", b"secret"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    // Redis 7.0.15's src/commands/{mset,msetnx,lpop,rpop}.json admit
    // minimum counts of 3, 3, 2 and 2 before processCommand checks auth.
    // msetGenericCommand checks pairs and popGenericCommand the maximum
    // only afterwards (src/t_string.c and src/t_list.c at that tag).
    for command in ["MSET", "MSETNX", "LPOP", "RPOP"] {
        let pairs = command.starts_with("MSET");
        let minimum = if pairs {
            vec![command, "arity:k"]
        } else {
            vec![command]
        };
        client
            .write_all(&resp(&minimum))
            .expect("send too few arguments while locked");
        let arity = format!(
            "-ERR wrong number of arguments for '{}' command\r\n",
            command.to_ascii_lowercase()
        );
        expect_replies(&mut client, arity.as_bytes(), command);
        client
            .write_all(&resp(&[command, "arity:k", "1", "extra"]))
            .expect("send a command-specific bad count while locked");
        expect_replies(
            &mut client,
            b"-NOAUTH Authentication required.\r\n",
            command,
        );
    }
    let mut batch = Vec::new();
    let mut eleven = vec!["DEL"];
    let keys = (0..10).map(|index| format!("k{index}")).collect::<Vec<_>>();
    eleven.extend(keys.iter().map(String::as_str));
    for request in [
        vec!["PING"],
        vec!["NOPE", "a"],
        vec!["GET"],
        vec!["CONFIG", "GET"],
        vec!["CONFIG", "GET", "save"],
        vec!["CLIENT", "FOO"],
        vec!["FUNCTION", "NOPE"],
        vec!["FUNCTION", "FLUSH"],
        vec!["DEBUG"],
        vec!["DEBUG", "LOG", "x"],
        vec!["INFO"],
        vec!["CONFIG", "RESETSTAT", "x"],
        vec!["HELLO", "2"],
        vec!["AUTH", "wrong"],
        vec!["AUTH", "secreT"],
        vec!["AUTH", "default", "wrong"],
        vec!["AUTH", "bob", "secret"],
        vec!["PING"],
        vec!["PING", "a", "b"],
        vec!["AUTH", "secret"],
        vec!["PING"],
        vec!["PING", "a", "b"],
        vec!["AUTH", "wrong"],
        vec!["PING"],
        vec!["CONFIG", "GET", "requirepass"],
        eleven,
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the locked batch");
    expect_replies(
        &mut client,
        b"-NOAUTH Authentication required.\r\n-ERR unknown command 'NOPE', with args beginning with: 'a' \r\n-ERR wrong number of arguments for 'get' command\r\n-ERR wrong number of arguments for 'config|get' command\r\n-NOAUTH Authentication required.\r\n-ERR unknown subcommand 'FOO'. Try CLIENT HELP.\r\n-ERR unknown subcommand 'NOPE'. Try FUNCTION HELP.\r\n-NOAUTH Authentication required.\r\n-ERR wrong number of arguments for 'debug' command\r\n-NOAUTH Authentication required.\r\n-NOAUTH Authentication required.\r\n-ERR wrong number of arguments for 'config|resetstat' command\r\n-NOAUTH HELLO must be called with the client already authenticated, otherwise the HELLO AUTH <user> <pass> option can be used to authenticate the client and select the RESP protocol version at the same time\r\n-WRONGPASS invalid username-password pair or user is disabled.\r\n-WRONGPASS invalid username-password pair or user is disabled.\r\n-WRONGPASS invalid username-password pair or user is disabled.\r\n-WRONGPASS invalid username-password pair or user is disabled.\r\n-NOAUTH Authentication required.\r\n-NOAUTH Authentication required.\r\n+OK\r\n+PONG\r\n-ERR wrong number of arguments for 'ping' command\r\n-WRONGPASS invalid username-password pair or user is disabled.\r\n+PONG\r\n*2\r\n$11\r\nrequirepass\r\n$6\r\nsecret\r\n:0\r\n",
        "the locked batch",
    );
    for command in ["MSET", "MSETNX", "LPOP", "RPOP"] {
        client
            .write_all(&resp(&[command, "arity:k", "1", "extra"]))
            .expect("send a command-specific bad count after authentication");
        let arity = format!(
            "-ERR wrong number of arguments for '{}' command\r\n",
            command.to_ascii_lowercase()
        );
        expect_replies(&mut client, arity.as_bytes(), command);
    }
    client
        .write_all(&resp(&["EXISTS", "arity:k"]))
        .expect("check rejected commands changed no key");
    expect_replies(&mut client, b":0\r\n", "rejected command side effects");
    drop(client);
    let mut client = connect_when_ready(port);
    let mut batch = resp(&["HELLO", "2", "AUTH", "default", "secret"]);
    batch.extend(resp(&["PING"]));
    client.write_all(&batch).expect("authenticate with HELLO");
    expect_replies(
        &mut client,
        b"*14\r\n$6\r\nserver\r\n$5\r\nredis\r\n$7\r\nversion\r\n$6\r\n7.0.15\r\n$5\r\nproto\r\n:2\r\n$2\r\nid\r\n:2\r\n$4\r\nmode\r\n$10\r\nstandalone\r\n$4\r\nrole\r\n$6\r\nmaster\r\n$7\r\nmodules\r\n*0\r\n+PONG\r\n",
        "HELLO with AUTH",
    );
    drop(client);
    let mut client = connect_when_ready(port);
    client
        .write_all(&resp(&[
            "ECHO", "a", "a", "a", "a", "a", "a", "a", "a", "a", "a",
        ]))
        .expect("send 11 elements while locked");
    expect_replies(
        &mut client,
        b"-ERR Protocol error: unauthenticated multibulk length\r\n",
        "11 elements while locked",
    );
    expect_closed(&mut client, "11 elements while locked");
    drop(client);
    let mut client = connect_when_ready(port);
    client
        .write_all(b"*2\r\n$4\r\nECHO\r\n$16385\r\n")
        .expect("send a long bulk string while locked");
    expect_replies(
        &mut client,
        b"-ERR Protocol error: unauthenticated bulk length\r\n",
        "16,385 bytes while locked",
    );
    expect_closed(&mut client, "16,385 bytes while locked");
    drop(client);
    let mut setter = connect_when_ready(port);
    let mut batch = resp(&["AUTH", "secret"]);
    batch.extend(resp(&["CONFIG", "SET", "requirepass", "other"]));
    batch.extend(resp(&["PING"]));
    batch.extend(resp(&["CONFIG", "GET", "requirepass"]));
    setter.write_all(&batch).expect("change the password");
    expect_replies(
        &mut setter,
        b"+OK\r\n+OK\r\n+PONG\r\n*2\r\n$11\r\nrequirepass\r\n$5\r\nother\r\n",
        "the password changed",
    );
    let mut waiting = connect_when_ready(port);
    let mut batch = resp(&["PING"]);
    batch.extend(resp(&["AUTH", "secret"]));
    waiting.write_all(&batch).expect("give the old password");
    expect_replies(
        &mut waiting,
        b"-NOAUTH Authentication required.\r\n-WRONGPASS invalid username-password pair or user is disabled.\r\n",
        "the old password",
    );
    setter
        .write_all(&resp(&["CONFIG", "SET", "requirepass", ""]))
        .expect("remove the password");
    expect_replies(&mut setter, b"+OK\r\n", "the password removed");
    let mut batch = resp(&["PING"]);
    batch.extend(resp(&["AUTH", "x"]));
    waiting
        .write_all(&batch)
        .expect("send once the password is removed");
    expect_replies(
        &mut waiting,
        b"+PONG\r\n-ERR AUTH <password> called without any password configured for the default user. Are you sure your configuration is correct?\r\n",
        "once the password is removed",
    );
    setter
        .write_all(&resp(&["CONFIG", "SET", "requirepass", "again"]))
        .expect("set a password again");
    expect_replies(&mut setter, b"+OK\r\n", "a password set again");
    waiting
        .write_all(&resp(&["PING"]))
        .expect("send once a password is set again");
    expect_replies(
        &mut waiting,
        b"-NOAUTH Authentication required.\r\n",
        "once a password is set again",
    );
    setter
        .write_all(&resp(&["CONFIG", "SET", "requirepass", ""]))
        .expect("remove the password again");
    expect_replies(&mut setter, b"+OK\r\n", "the password removed again");
    waiting
        .write_all(&resp(&["AUTH", "default", "x"]))
        .expect("authenticate with no password set");
    expect_replies(&mut waiting, b"+OK\r\n", "AUTH with no password set");
    setter
        .write_all(&resp(&["CONFIG", "SET", "requirepass", "again"]))
        .expect("set a password once more");
    expect_replies(&mut setter, b"+OK\r\n", "a password set once more");
    waiting
        .write_all(&resp(&["PING"]))
        .expect("send once authenticated");
    expect_replies(&mut waiting, b"+PONG\r\n", "once authenticated");
    setter
        .write_all(&resp(&["CONFIG", "SET", "requirepass", ""]))
        .expect("remove the password for the last connection");
    expect_replies(&mut setter, b"+OK\r\n", "the password removed at last");
    drop(waiting);
    drop(setter);
    let mut fresh = connect_when_ready(port);
    fresh
        .write_all(&resp(&["PING"]))
        .expect("send with no password");
    expect_replies(
        &mut fresh,
        b"+PONG\r\n",
        "a new connection with no password",
    );
    let mut batch = resp(&["CONFIG", "SET", "requirepass", "last"]);
    batch.extend(resp(&["PING"]));
    fresh
        .write_all(&batch)
        .expect("set a password from a connection accepted with none");
    expect_replies(
        &mut fresh,
        b"+OK\r\n+PONG\r\n",
        "a connection accepted with no password, once one is set",
    );
    drop(fresh);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn answers the connection commands as Redis does. CLIENT ID counts the
/// connections from 1 in the order firn accepted them, and HELLO reports the
/// same id; CLIENT SETNAME gives a name, refuses one with a space keeping the
/// old one, and removes it with the empty name; CLIENT SETINFO, which Redis
/// 7.0 does not have, is an unknown subcommand; HELLO answers RESP2's map with
/// no version or version 2 and refuses 1 and 3 as unsupported, since firn
/// speaks RESP2 alone, and its SETNAME names the connection, an option's name
/// read up to a zero byte as Redis's strcasecmp reads it; AUTH without a
/// configured password is answered with Redis's error for the password alone
/// and succeeds for the user default; SELECT takes 0 alone, as Redis does with
/// one database; COMMAND and COMMAND COUNT describe no command and COMMAND
/// DOCS is an unknown subcommand; TIME answers the calendar time; INFO
/// answers Redis's sections in Redis's form and order, the default ones, all
/// of them for all or everything, or those named, an unknown name adding none,
/// with the real port, two clients connected, connections accepted, calendar
/// time and uptime, and its cluster, keyspace and modules sections byte for
/// byte as Redis answers them, the keyspace section with no line while the
/// keyspace is empty; CONFIG RESETSTAT zeroes the connections INFO counts;
/// and QUIT answers OK and closes the connection, leaving the request after it
/// unanswered. The expected bytes are redis-server 7.0.15's, started with one
/// database, but for the ids and HELLO 3, which Redis would answer in RESP3.
#[cfg(target_os = "linux")]
#[test]
fn firn_answers_connection_commands_as_redis_does() {
    let program = firn();
    let spawned = Instant::now();
    let child = program.spawn_on_route(true, &[b"0", b"3"]);
    let port = reported_port(&child);
    let text = port.to_string();
    let mut client = connect_when_ready(port);
    let mut batch = Vec::new();
    for request in [
        vec!["CLIENT", "ID"],
        vec!["CLIENT", "GETNAME"],
        vec!["CLIENT", "SETNAME", "conn-1"],
        vec!["CLIENT", "GETNAME"],
        vec!["CLIENT", "SETNAME", "a b"],
        vec!["CLIENT", "GETNAME"],
        vec!["CLIENT", "SETNAME", ""],
        vec!["CLIENT", "GETNAME"],
        vec!["CLIENT", "SETINFO", "lib-name", "x"],
        vec!["CLIENT", "ID", "x"],
        vec!["CLIENT"],
        vec!["HELLO"],
        vec!["HELLO", "3"],
        vec!["HELLO", "1"],
        vec!["HELLO", "x"],
        vec!["HELLO", "2", "SETNAME", "via-hello"],
        vec!["CLIENT", "GETNAME"],
        vec!["HELLO", "2", "FOO"],
        vec!["HELLO", "2", "SETNAME\0x", "via-zero"],
        vec!["CLIENT", "GETNAME"],
        vec!["HELLO", "2", "AUTH\0x", "default", "x"],
        vec!["AUTH", "x"],
        vec!["AUTH", "default", "x"],
        vec!["SELECT", "0"],
        vec!["SELECT", "1"],
        vec!["SELECT", "abc"],
        vec!["SELECT", "3000000000"],
        vec!["COMMAND"],
        vec!["COMMAND", "COUNT"],
        vec!["COMMAND", "COUNT", "x"],
        vec!["COMMAND", "DOCS"],
        vec!["TIME", "x"],
        vec!["INFO", "keyspace"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the connection batch");
    let hello = "*14\r\n$6\r\nserver\r\n$5\r\nredis\r\n$7\r\nversion\r\n$6\r\n7.0.15\r\n$5\r\nproto\r\n:2\r\n$2\r\nid\r\n:1\r\n$4\r\nmode\r\n$10\r\nstandalone\r\n$4\r\nrole\r\n$6\r\nmaster\r\n$7\r\nmodules\r\n*0\r\n";
    let expected = format!(
        ":1\r\n$-1\r\n+OK\r\n$6\r\nconn-1\r\n-ERR Client names cannot contain spaces, newlines or special characters.\r\n$6\r\nconn-1\r\n+OK\r\n$-1\r\n-ERR unknown subcommand 'SETINFO'. Try CLIENT HELP.\r\n-ERR wrong number of arguments for 'client|id' command\r\n-ERR wrong number of arguments for 'client' command\r\n{hello}-NOPROTO unsupported protocol version\r\n-NOPROTO unsupported protocol version\r\n-ERR Protocol version is not an integer or out of range\r\n{hello}$9\r\nvia-hello\r\n-ERR Syntax error in HELLO option 'FOO'\r\n{hello}$8\r\nvia-zero\r\n{hello}-ERR AUTH <password> called without any password configured for the default user. Are you sure your configuration is correct?\r\n+OK\r\n+OK\r\n-ERR DB index is out of range\r\n-ERR value is not an integer or out of range\r\n-ERR value is out of range, value must between -2147483648 and 2147483647\r\n*0\r\n:0\r\n-ERR wrong number of arguments for 'command|count' command\r\n-ERR unknown subcommand 'DOCS'. Try COMMAND HELP.\r\n-ERR wrong number of arguments for 'time' command\r\n$12\r\n# Keyspace\r\n\r\n"
    );
    expect_replies(&mut client, expected.as_bytes(), "the connection batch");
    let before = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("the host clock is past 1970")
        .as_secs();
    client.write_all(&resp(&["TIME"])).expect("ask the time");
    assert_eq!(reply_line(&mut client, "TIME"), "*2\r\n");
    assert_eq!(reply_line(&mut client, "TIME's seconds"), "$10\r\n");
    let seconds = reply_line(&mut client, "TIME's seconds");
    let seconds = seconds.trim_end().parse::<u64>().expect("TIME's seconds");
    assert!(
        seconds + 5 >= before && seconds <= before + 5,
        "{seconds} against {before}"
    );
    let length = reply_line(&mut client, "TIME's microseconds");
    let micro = reply_line(&mut client, "TIME's microseconds");
    let micro = micro.trim_end();
    assert_eq!(length, format!("${}\r\n", micro.len()));
    assert!(micro.parse::<u64>().expect("TIME's microseconds") < 1_000_000);
    let mut batch = resp(&["SET", "k", "v"]);
    for request in [
        vec!["INFO", "cluster"],
        vec!["INFO", "NoSuch"],
        vec!["INFO", "KEYSPACE\0x", "nosuch"],
        vec!["INFO", "module_list"],
    ] {
        batch.extend(resp(&request));
    }
    client
        .write_all(&batch)
        .expect("ask for INFO's fixed sections");
    expect_replies(
        &mut client,
        b"+OK\r\n$30\r\n# Cluster\r\ncluster_enabled:0\r\n\r\n$0\r\n\r\n$44\r\n# Keyspace\r\ndb0:keys=1,expires=0,avg_ttl=0\r\n\r\n$11\r\n# Modules\r\n\r\n",
        "INFO's fixed sections",
    );
    let defaults = [
        "Server",
        "Clients",
        "Memory",
        "Persistence",
        "Stats",
        "Replication",
        "CPU",
        "Modules",
        "Errorstats",
        "Cluster",
        "Keyspace",
    ];
    let everything = [
        "Server",
        "Clients",
        "Memory",
        "Persistence",
        "Stats",
        "Replication",
        "CPU",
        "Modules",
        "Commandstats",
        "Errorstats",
        "Latencystats",
        "Cluster",
        "Keyspace",
    ];
    for (request, sections) in [
        (vec!["INFO", "cpu", "DEFAULT", "cpu"], &defaults[..]),
        (vec!["INFO", "everything"], &everything[..]),
        (vec!["INFO", "All"], &everything[..]),
        (vec!["INFO", "stats", "server"], &["Server", "Stats"][..]),
    ] {
        client.write_all(&resp(&request)).expect("ask for INFO");
        let info = bulk_reply(&mut client, "INFO");
        assert_eq!(info_sections(&info, "INFO"), sections, "{request:?}");
    }
    let mut second = connect_when_ready(port);
    second
        .write_all(&resp(&["PING"]))
        .expect("send a ping on a second connection");
    expect_replies(&mut second, b"+PONG\r\n", "a second connection");
    let before = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("the host clock is past 1970")
        .as_micros();
    client.write_all(&resp(&["INFO"])).expect("ask for INFO");
    let info = bulk_reply(&mut client, "INFO");
    assert_eq!(info_sections(&info, "INFO"), &defaults[..]);
    for (field, value) in [
        ("redis_version", "7.0.15"),
        ("redis_git_sha1", "00000000"),
        ("tcp_port", text.as_str()),
        ("uptime_in_days", "0"),
        ("connected_clients", "2"),
        ("loading", "0"),
        ("aof_enabled", "0"),
        ("aof_rewrite_in_progress", "0"),
        ("aof_rewrite_scheduled", "0"),
        ("total_connections_received", "2"),
        ("role", "master"),
    ] {
        assert_eq!(
            info_field(&info, field).as_deref(),
            Some(value),
            "INFO's {field}"
        );
    }
    let now = info_field(&info, "server_time_usec")
        .and_then(|value| value.parse::<u128>().ok())
        .expect("INFO's server_time_usec");
    assert!(
        now + 5_000_000 >= before && now <= before + 5_000_000,
        "{now} against {before}"
    );
    let uptime = info_field(&info, "uptime_in_seconds")
        .and_then(|value| value.parse::<u64>().ok())
        .expect("INFO's uptime_in_seconds");
    let elapsed = spawned.elapsed().as_secs();
    assert!(
        uptime <= elapsed + 1,
        "{uptime} seconds up, {elapsed} since the start"
    );
    drop(second);
    let mut batch = resp(&["CONFIG", "RESETSTAT"]);
    batch.extend(resp(&["INFO", "stats"]));
    client.write_all(&batch).expect("reset the counts");
    expect_replies(&mut client, b"+OK\r\n", "CONFIG RESETSTAT");
    let stats = bulk_reply(&mut client, "INFO stats");
    assert_eq!(
        info_field(&stats, "total_connections_received").as_deref(),
        Some("0")
    );
    let mut batch = resp(&["QUIT"]);
    batch.extend(resp(&["PING"]));
    client.write_all(&batch).expect("send QUIT and a ping");
    expect_replies(&mut client, b"+OK\r\n", "QUIT");
    expect_closed(&mut client, "after QUIT");
    drop(client);
    let mut client = connect_when_ready(port);
    client
        .write_all(&resp(&["CLIENT", "ID"]))
        .expect("ask the third connection's id");
    expect_replies(&mut client, b":3\r\n", "the third connection's id");
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// Reads one RESP2 reply of bulk strings: a bulk string, none for the null
/// bulk string, or each element of an array of bulk strings.
#[cfg(target_os = "linux")]
fn bulk_strings(stream: &mut TcpStream, what: &str) -> Vec<String> {
    let number = |line: &str| -> i64 {
        line[1..line.len() - 2]
            .parse()
            .unwrap_or_else(|_| panic!("{what}: not a count: {line:?}"))
    };
    let body = |stream: &mut TcpStream, line: &str| -> Option<String> {
        let length = usize::try_from(number(line)).ok()?;
        let mut bytes = vec![0_u8; length + 2];
        stream
            .read_exact(&mut bytes)
            .unwrap_or_else(|error| panic!("{what}: {error}"));
        bytes.truncate(length);
        Some(String::from_utf8_lossy(&bytes).into_owned())
    };
    let header = reply_line(stream, what);
    if header.starts_with('$') {
        return body(stream, &header).into_iter().collect();
    }
    assert!(
        header.starts_with('*'),
        "{what}: not bulk strings: {header:?}"
    );
    (0..number(&header))
        .map(|_| {
            let line = reply_line(stream, what);
            assert!(line.starts_with('$'), "{what}: not a bulk string: {line:?}");
            body(stream, &line).unwrap_or_else(|| panic!("{what}: a null element"))
        })
        .collect()
}

/// The commands an append-only file holds, each a RESP array of bulk
/// strings, up to the first one not yet written whole.
#[cfg(target_os = "linux")]
fn aof_records(bytes: &[u8]) -> Vec<Vec<String>> {
    fn number(bytes: &[u8], at: &mut usize, marker: u8) -> Option<usize> {
        if bytes.get(*at) != Some(&marker) {
            return None;
        }
        let end = *at + bytes[*at..].windows(2).position(|pair| pair == b"\r\n")?;
        let value = std::str::from_utf8(&bytes[*at + 1..end])
            .ok()?
            .parse()
            .ok()?;
        *at = end + 2;
        Some(value)
    }
    let mut records = Vec::new();
    let mut at = 0;
    while let Some(count) = number(bytes, &mut at, b'*') {
        let mut record = Vec::new();
        for _ in 0..count {
            let Some(length) = number(bytes, &mut at, b'$') else {
                return records;
            };
            let Some(body) = bytes.get(at..at + length) else {
                return records;
            };
            record.push(String::from_utf8_lossy(body).into_owned());
            at += length + 2;
        }
        if at > bytes.len() {
            break;
        }
        records.push(record);
    }
    records
}

/// firn answers hash updates, numeric increments, random field draws and
/// sorted-set updates, ranges, ranks and removals as Redis does, including
/// ranges in sets of 200 members. The expected bytes are those redis-server
/// 7.0.15 returns for the same requests.
#[cfg(target_os = "linux")]
#[test]
fn firn_answers_the_value_types_as_redis_does_with_hashes_and_sorted_sets() {
    let program = firn();
    let child = program.spawn_on_route(true, &[b"0", b"1"]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the client's waits");
    let mut batch = Vec::new();
    for request in [
        vec!["HSET", "hash", "f", "v", "g", "2"],
        vec!["HMSET", "hash", "x", "1", "y", "2"],
        vec!["HMSET", "hash", "z"],
        vec!["HSET", "hash", "x", "1", "z"],
        vec!["HMGET", "hash", "f", "nope", "x"],
        vec!["HMGET", "nohash", "a", "b"],
        vec!["HDEL", "hash", "x", "nope", "y", "x"],
        vec!["HEXISTS", "hash", "f"],
        vec!["HEXISTS", "hash", "x"],
        vec!["HSTRLEN", "hash", "f"],
        vec!["HSTRLEN", "hash", "nope"],
        vec!["HLEN", "hash"],
        vec!["HLEN", "nohash"],
        vec!["HINCRBY", "hash", "g", "40"],
        vec!["HINCRBY", "hash", "f", "1"],
        vec!["HINCRBY", "hash", "g", "9223372036854775807"],
        vec!["HINCRBY", "hash", "g", "x"],
        vec!["HINCRBY", "hash", "new", "-5"],
        vec!["HINCRBYFLOAT", "hash", "r", "0.1"],
        vec!["HINCRBYFLOAT", "hash", "r", "0.2"],
        vec!["HINCRBYFLOAT", "hash", "t", "3.814697265625e-06"],
        vec!["HINCRBYFLOAT", "hash", "u", "0x1p-16445"],
        vec!["HINCRBYFLOAT", "hash", "u", "1.2e4932"],
        vec!["HINCRBYFLOAT", "hash", "w", "18446744073709551615"],
        vec!["HINCRBYFLOAT", "hash", "w", "0.5"],
        vec!["HINCRBYFLOAT", "hash", "f", "1"],
        vec!["HINCRBYFLOAT", "hash", "r", "inf"],
        vec!["HINCRBYFLOAT", "hash", "r", "1\0"],
        vec!["HINCRBYFLOAT", "hash", "r", "nan"],
        vec!["HINCRBYFLOAT", "hash", "r", " 1"],
        vec!["HINCRBYFLOAT", "hash", "big", "1e400"],
        vec!["HINCRBYFLOAT", "hash", "zero", "-0"],
        vec!["HINCRBYFLOAT", "hash", "zero", "-1e-30"],
        vec!["HSET", "hash", "i", "inf"],
        vec!["HINCRBYFLOAT", "hash", "i", "1"],
        vec!["HSETNX", "hash", "f", "w"],
        vec!["HSETNX", "hash", "n", "w"],
        vec!["HSETNX", "fresh", "a", "1"],
        vec!["HSET", "single", "a", "b"],
        vec!["HGETALL", "single"],
        vec!["HKEYS", "single"],
        vec!["HVALS", "single"],
        vec!["HGETALL", "nohash"],
        vec!["HDEL", "single", "a"],
        vec!["EXISTS", "single"],
        vec!["SET", "text", "v"],
        vec!["HGET", "text", "f"],
        vec!["HMGET", "text", "f"],
        vec!["HINCRBYFLOAT", "text", "f", "x"],
        vec!["HINCRBYFLOAT", "text", "f", "1"],
        vec!["HRANDFIELD", "nohash"],
        vec!["HRANDFIELD", "nohash", "3"],
        vec!["HRANDFIELD", "hash", "1", "WITHVALUE"],
        vec!["HRANDFIELD", "hash", "-4611686018427387904", "WITHVALUES"],
        vec!["HRANDFIELD", "hash", "-9223372036854775808"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the hash batch");
    expect_replies(
        &mut client,
        b":2\r\n+OK\r\n-ERR wrong number of arguments for 'hmset' command\r\n-ERR wrong number of arguments for 'hset' command\r\n*3\r\n$1\r\nv\r\n$-1\r\n$1\r\n1\r\n*2\r\n$-1\r\n$-1\r\n:2\r\n:1\r\n:0\r\n:1\r\n:0\r\n:2\r\n:0\r\n:42\r\n-ERR hash value is not an integer\r\n-ERR increment or decrement would overflow\r\n-ERR value is not an integer or out of range\r\n:-5\r\n$3\r\n0.1\r\n$3\r\n0.3\r\n$19\r\n0.00000381469726562\r\n$1\r\n0\r\n-ERR value is not a valid float\r\n$20\r\n18446744073709551615\r\n$20\r\n18446744073709551616\r\n-ERR hash value is not a float\r\n-ERR value is NaN or Infinity\r\n-ERR value is not a valid float\r\n-ERR value is not a valid float\r\n-ERR value is not a valid float\r\n$401\r\n10000000000000000000281880683947586514586453433629052038625910693539685534008629862039363994848324160522094053927317616200295822777259255734023828976593340661017797447434546173917862448116674971723778943824391593338047470675026246684401359237513603830343735485505244955964979021825038280091068414947402456898653040951017512658092615827588920183472511643316591362664138176309734806343732497430221946880\r\n$1\r\n0\r\n$1\r\n0\r\n:1\r\n-ERR increment would produce NaN or Infinity\r\n:0\r\n:1\r\n:1\r\n:1\r\n*2\r\n$1\r\na\r\n$1\r\nb\r\n*1\r\n$1\r\na\r\n*1\r\n$1\r\nb\r\n*0\r\n:1\r\n:0\r\n+OK\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n-ERR value is not a valid float\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n$-1\r\n*0\r\n-ERR syntax error\r\n-ERR value is out of range\r\n-ERR value is out of range, value must between -9223372036854775807 and 9223372036854775807\r\n",
        "the hash batch",
    );
    let mut batch = Vec::new();
    for request in [
        vec!["ZADD", "zset", "1", "a", "2", "b", "3", "c", "4", "d"],
        vec!["ZADD", "zset", "NX", "CH", "9", "a", "5", "e"],
        vec!["ZADD", "zset", "XX", "CH", "1.5", "a", "9", "nobody"],
        vec!["ZADD", "zset", "GT", "CH", "0", "b", "10", "c"],
        vec!["ZADD", "zset", "LT", "100", "d"],
        vec!["ZADD", "zset", "INCR", "1", "a"],
        vec!["ZADD", "zset", "INCR", "NX", "1", "a"],
        vec!["ZADD", "zset", "nx", "xx", "1", "a"],
        vec!["ZADD", "zset", "gt", "lt", "1", "a"],
        vec!["ZADD", "zset", "incr", "1", "a", "2", "b"],
        vec!["ZADD", "zset", "ch"],
        vec!["ZINCRBY", "zset", "-0", "fresh"],
        vec!["ZSCORE", "zset", "fresh"],
        vec!["ZINCRBY", "zset", "inf", "inc"],
        vec!["ZINCRBY", "zset", "-inf", "inc"],
        vec!["ZRANGE", "zset", "0", "-1", "WITHSCORES"],
        vec!["ZRANGE", "zset", "1", "2", "REV"],
        vec!["ZRANGE", "zset", "(2", "+inf", "BYSCORE", "LIMIT", "1", "2"],
        vec![
            "ZRANGE",
            "zset",
            "+inf",
            "(2",
            "BYSCORE",
            "REV",
            "WITHSCORES",
        ],
        vec!["ZRANGE", "zset", "0", "-1", "LIMIT", "1", "2"],
        vec!["ZRANGE", "zset", "0", "-1", "REV", "REV"],
        vec!["ZREVRANGE", "zset", "0", "1"],
        vec!["ZRANGEBYSCORE", "zset", "-inf", "2.5"],
        vec!["ZREVRANGEBYSCORE", "zset", "10", "(2"],
        vec!["ZRANGEBYSCORE", "zset", " 2", "1e400"],
        vec!["ZRANGEBYSCORE", "zset", "", "("],
        vec!["ZRANGEBYSCORE", "zset", "x", "1"],
        vec!["ZRANGEBYSCORE", "zset", "1", "2", "REV"],
        vec!["ZADD", "lex", "0", "a", "0", "b", "0", "c", "0", "d"],
        vec!["ZRANGEBYLEX", "lex", "[b", "(d"],
        vec!["ZREVRANGEBYLEX", "lex", "+", "-", "LIMIT", "1", "2"],
        vec!["ZRANGE", "lex", "-", "+", "BYLEX", "WITHSCORES"],
        vec!["ZRANGEBYLEX", "lex", "b", "+"],
        vec!["ZLEXCOUNT", "lex", "[b", "+"],
        vec!["ZADD", "mixed", "1", "d", "2", "a", "3", "c", "4", "b"],
        vec!["ZRANGEBYLEX", "mixed", "[b", "[c"],
        vec!["ZRANGEBYLEX", "mixed", "[a", "[c"],
        vec!["ZRANGEBYLEX", "mixed", "[c", "+"],
        vec!["ZREVRANGEBYLEX", "mixed", "[b", "[a"],
        vec!["ZCOUNT", "zset", "(2", "10"],
        vec!["ZRANK", "zset", "c"],
        vec!["ZREVRANK", "zset", "c"],
        vec!["ZRANK", "zset", "nope"],
        vec!["ZMSCORE", "zset", "a", "nope", "e"],
        vec!["ZMSCORE", "nozset", "a"],
        vec!["ZREM", "zset", "e", "nope"],
        vec!["ZPOPMAX", "zset", "2"],
        vec!["ZPOPMIN", "zset", "x"],
        vec!["ZPOPMIN", "zset", "1", "2"],
        vec!["ZPOPMIN", "text", "0"],
        vec![
            "ZADD", "ranks", "1", "a", "2", "b", "3", "c", "4", "d", "5", "e",
        ],
        vec!["ZREMRANGEBYRANK", "ranks", "-2", "-1"],
        vec!["ZREMRANGEBYSCORE", "ranks", "(1", "2"],
        vec!["ZREMRANGEBYLEX", "lex", "[b", "[c"],
        vec!["ZRANGE", "ranks", "0", "-1"],
        vec!["ZRANGE", "lex", "0", "-1"],
        vec!["ZREMRANGEBYRANK", "ranks", "0", "-1"],
        vec!["EXISTS", "ranks"],
        vec!["ZRANGE", "text", "0", "-1"],
        vec!["ZCOUNT", "text", "0", "1"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the sorted-set batch");
    expect_replies(
        &mut client,
        b":4\r\n:1\r\n:1\r\n:1\r\n:0\r\n$3\r\n2.5\r\n$-1\r\n-ERR XX and NX options at the same time are not compatible\r\n-ERR GT, LT, and/or NX options at the same time are not compatible\r\n-ERR INCR option supports a single increment-element pair\r\n-ERR wrong number of arguments for 'zadd' command\r\n$2\r\n-0\r\n$1\r\n0\r\n$3\r\ninf\r\n-ERR resulting score is not a number (NaN)\r\n*14\r\n$5\r\nfresh\r\n$1\r\n0\r\n$1\r\nb\r\n$1\r\n2\r\n$1\r\na\r\n$3\r\n2.5\r\n$1\r\nd\r\n$1\r\n4\r\n$1\r\ne\r\n$1\r\n5\r\n$1\r\nc\r\n$2\r\n10\r\n$3\r\ninc\r\n$3\r\ninf\r\n*2\r\n$1\r\nc\r\n$1\r\ne\r\n*2\r\n$1\r\nd\r\n$1\r\ne\r\n*10\r\n$3\r\ninc\r\n$3\r\ninf\r\n$1\r\nc\r\n$2\r\n10\r\n$1\r\ne\r\n$1\r\n5\r\n$1\r\nd\r\n$1\r\n4\r\n$1\r\na\r\n$3\r\n2.5\r\n-ERR syntax error, LIMIT is only supported in combination with either BYSCORE or BYLEX\r\n-ERR syntax error\r\n*2\r\n$3\r\ninc\r\n$1\r\nc\r\n*3\r\n$5\r\nfresh\r\n$1\r\nb\r\n$1\r\na\r\n*4\r\n$1\r\nc\r\n$1\r\ne\r\n$1\r\nd\r\n$1\r\na\r\n*6\r\n$1\r\nb\r\n$1\r\na\r\n$1\r\nd\r\n$1\r\ne\r\n$1\r\nc\r\n$3\r\ninc\r\n*0\r\n-ERR min or max is not a float\r\n-ERR syntax error\r\n:4\r\n*2\r\n$1\r\nb\r\n$1\r\nc\r\n*2\r\n$1\r\nc\r\n$1\r\nb\r\n-ERR syntax error, WITHSCORES not supported in combination with BYLEX\r\n-ERR min or max not valid string range item\r\n:3\r\n:4\r\n*0\r\n*0\r\n*0\r\n*0\r\n:4\r\n:5\r\n:1\r\n$-1\r\n*3\r\n$3\r\n2.5\r\n$-1\r\n$1\r\n5\r\n*1\r\n$-1\r\n:1\r\n*4\r\n$3\r\ninc\r\n$3\r\ninf\r\n$1\r\nc\r\n$2\r\n10\r\n-ERR value is out of range, must be positive\r\n-ERR syntax error\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n:5\r\n:2\r\n:1\r\n:2\r\n*2\r\n$1\r\na\r\n$1\r\nc\r\n*2\r\n$1\r\na\r\n$1\r\nd\r\n:2\r\n:0\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n-WRONGTYPE Operation against a key holding the wrong kind of value\r\n",
        "the sorted-set batch",
    );
    let fields = [
        ("f1", "v1"),
        ("f2", "v2"),
        ("f3", "v3"),
        ("f4", "v4"),
        ("f5", "v5"),
    ];
    let mut fill = vec!["HSET", "drawn"];
    for (field, value) in fields {
        fill.push(field);
        fill.push(value);
    }
    client
        .write_all(&resp(&fill))
        .expect("fill the hash to draw from");
    expect_replies(&mut client, b":5\r\n", "the hash to draw from");
    for (count, values) in [
        (None, false),
        (Some(3), false),
        (Some(9), false),
        (Some(-9), false),
        (Some(2), true),
        (Some(-4), true),
    ] {
        let number = count.map(|count: i64| count.to_string());
        let mut request = vec!["HRANDFIELD", "drawn"];
        request.extend(number.as_deref());
        if values {
            request.push("WITHVALUES");
        }
        client.write_all(&resp(&request)).expect("draw fields");
        let what = format!("{request:?}");
        let drawn = bulk_strings(&mut client, &what);
        let names = if values {
            assert_eq!(drawn.len() % 2, 0, "{what}: {drawn:?}");
            for pair in drawn.chunks(2) {
                let value = fields
                    .iter()
                    .find(|(field, _)| *field == pair[0])
                    .map(|(_, value)| *value);
                assert_eq!(value, Some(pair[1].as_str()), "{what}: {drawn:?}");
            }
            drawn.iter().step_by(2).cloned().collect::<Vec<_>>()
        } else {
            drawn
        };
        let wanted = match count {
            None => 1,
            Some(count) if count >= 0 => count.min(fields.len() as i64) as usize,
            Some(count) => count.unsigned_abs() as usize,
        };
        assert_eq!(names.len(), wanted, "{what}: {names:?}");
        assert!(
            names
                .iter()
                .all(|name| fields.iter().any(|(field, _)| field == name)),
            "{what}: {names:?}"
        );
        if !matches!(count, Some(count) if count < 0) {
            let distinct = names.iter().collect::<std::collections::BTreeSet<_>>();
            assert_eq!(distinct.len(), names.len(), "{what}: {names:?}");
        }
    }
    let mut draws = Vec::new();
    for _ in 0..50 {
        draws.extend(resp(&["HRANDFIELD", "drawn"]));
    }
    client.write_all(&draws).expect("draw single fields");
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..50 {
        seen.extend(bulk_strings(&mut client, "a single draw"));
    }
    assert!(seen.len() > 1, "fifty draws all chose {seen:?}");
    let words = |list: &[&str]| list.iter().map(|word| word.to_string()).collect::<Vec<_>>();
    let array = |items: Vec<String>| {
        let mut text = format!("*{}\r\n", items.len());
        for item in items {
            text.push_str(&format!("${}\r\n{item}\r\n", item.len()));
        }
        text
    };
    let scored = |index: usize| format!("m{index:03}");
    let equal = |index: usize| format!("w{index:03}");
    let mut scored_set = words(&["ZADD", "big"]);
    let mut equal_set = words(&["ZADD", "lexbig"]);
    for index in 0..200 {
        scored_set.push(index.to_string());
        scored_set.push(scored(index));
        equal_set.push("0".to_owned());
        equal_set.push(equal(index));
    }
    let checks = [
        (scored_set, ":200\r\n".to_owned()),
        (
            words(&["ZRANGE", "big", "37", "41"]),
            array((37..42).map(scored).collect()),
        ),
        (
            words(&["ZRANGE", "big", "0", "2", "REV"]),
            array([199, 198, 197].map(scored).to_vec()),
        ),
        (
            words(&["ZRANGEBYSCORE", "big", "(99.5", "102"]),
            array((100..103).map(scored).collect()),
        ),
        (
            words(&["ZREVRANGEBYSCORE", "big", "150", "-inf", "LIMIT", "10", "3"]),
            array([140, 139, 138].map(scored).to_vec()),
        ),
        (words(&["ZRANK", "big", "m123"]), ":123\r\n".to_owned()),
        (words(&["ZREVRANK", "big", "m123"]), ":76\r\n".to_owned()),
        (words(&["ZCOUNT", "big", "10", "(20"]), ":10\r\n".to_owned()),
        (
            words(&["ZREMRANGEBYSCORE", "big", "50", "(60"]),
            ":10\r\n".to_owned(),
        ),
        (
            words(&["ZRANGE", "big", "49", "51", "WITHSCORES"]),
            array(words(&["m049", "49", "m060", "60", "m061", "61"])),
        ),
        (
            words(&["ZREMRANGEBYRANK", "big", "0", "9"]),
            ":10\r\n".to_owned(),
        ),
        (words(&["ZCARD", "big"]), ":180\r\n".to_owned()),
        (
            words(&["ZPOPMAX", "big", "2"]),
            array(words(&["m199", "199", "m198", "198"])),
        ),
        (equal_set, ":200\r\n".to_owned()),
        (
            words(&["ZRANGEBYLEX", "lexbig", "[w123", "(w127"]),
            array((123..127).map(equal).collect()),
        ),
        (
            words(&["ZREVRANGEBYLEX", "lexbig", "(w050", "-", "LIMIT", "0", "2"]),
            array([49, 48].map(equal).to_vec()),
        ),
        (
            words(&["ZLEXCOUNT", "lexbig", "[w100", "+"]),
            ":100\r\n".to_owned(),
        ),
        (
            words(&["ZREMRANGEBYLEX", "lexbig", "-", "(w100"]),
            ":100\r\n".to_owned(),
        ),
        (
            words(&["ZRANGE", "lexbig", "0", "0"]),
            array(vec![equal(100)]),
        ),
    ];
    let mut batch = Vec::new();
    let mut expected = String::new();
    for (request, reply) in &checks {
        let request = request.iter().map(String::as_str).collect::<Vec<_>>();
        batch.extend(resp(&request));
        expected.push_str(reply);
    }
    client.write_all(&batch).expect("send the large sets");
    expect_replies(&mut client, expected.as_bytes(), "the sets of 200 members");
    // A set of 300 members added in a scattered order, each score held by
    // four members, so that runs of equal scores, ordered by member as Redis
    // orders them, cross the tree's node boundaries. Every expected reply is
    // computed here from Redis's documented order: by score, then by member
    // bytes; ZRANK counts the members before one, ZREVRANK those after it.
    let spread = |index: usize| format!("s{index:03}");
    let mut ordered = (0..300_usize)
        .map(|index| (index % 75, spread(index)))
        .collect::<Vec<_>>();
    ordered.sort();
    let mut scattered_set = words(&["ZADD", "spread"]);
    for step in 0..300_usize {
        let index = step * 7 % 300;
        scattered_set.push((index % 75).to_string());
        scattered_set.push(spread(index));
    }
    let mut checks = vec![(scattered_set, ":300\r\n".to_owned())];
    for (rank, (_, member)) in ordered.iter().enumerate() {
        checks.push((
            words(&["ZRANK", "spread", member.as_str()]),
            format!(":{rank}\r\n"),
        ));
        checks.push((
            words(&["ZREVRANK", "spread", member.as_str()]),
            format!(":{}\r\n", 299 - rank),
        ));
    }
    let bound = |score: usize, open: bool| {
        if open {
            format!("({score}")
        } else {
            score.to_string()
        }
    };
    for low in (0..75_usize).step_by(4) {
        let high = low + 3;
        for (low_open, high_open) in [(false, false), (true, false), (false, true), (true, true)] {
            let within = ordered
                .iter()
                .filter(|(score, _)| {
                    (if low_open { *score > low } else { *score >= low })
                        && (if high_open { *score < high } else { *score <= high })
                })
                .map(|(_, member)| member.clone())
                .collect::<Vec<_>>();
            let min = bound(low, low_open);
            let max = bound(high, high_open);
            checks.push((
                words(&["ZRANGEBYSCORE", "spread", min.as_str(), max.as_str(), "LIMIT", "1", "6"]),
                array(within.iter().skip(1).take(6).cloned().collect()),
            ));
            checks.push((
                words(&["ZREVRANGEBYSCORE", "spread", max.as_str(), min.as_str(), "LIMIT", "2", "5"]),
                array(within.iter().rev().skip(2).take(5).cloned().collect()),
            ));
            checks.push((
                words(&["ZCOUNT", "spread", min.as_str(), max.as_str()]),
                format!(":{}\r\n", within.len()),
            ));
        }
    }
    checks.push((
        words(&["ZRANGE", "spread", "(1", "-inf", "BYSCORE", "REV"]),
        array(ordered[..4].iter().rev().map(|(_, member)| member.clone()).collect()),
    ));
    checks.push((
        words(&["ZRANGE", "spread", "(73", "+inf", "BYSCORE"]),
        array(ordered[296..].iter().map(|(_, member)| member.clone()).collect()),
    ));
    let mut batch = Vec::new();
    let mut expected = String::new();
    for (request, reply) in &checks {
        let request = request.iter().map(String::as_str).collect::<Vec<_>>();
        batch.extend(resp(&request));
        expected.push_str(reply);
    }
    client.write_all(&batch).expect("send the scattered set");
    expect_replies(
        &mut client,
        expected.as_bytes(),
        "the scattered set of 300 members",
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0);
}

/// firn replays hash and sorted-set writes from its append-only file.
/// The file records HINCRBYFLOAT's sum as the HSET of its text, as Redis
/// propagates it, so after the restart 0.1 and 0.2 read back as 0.3; HDEL's
/// removal holds, and HSETNX refuses to replace an existing field before the
/// restart. Each hash write path that finds its key expired, a key set already
/// expired with
/// PXAT 1, records the removal before its own record, so that after the
/// restart HSET's, HSETNX's, HINCRBY's and HINCRBYFLOAT's new hashes hold
/// and a SET with NX after HDEL holds its value, where a replay that kept the
/// old string would refuse each. ZADD
/// with INCR and ZINCRBY are recorded as sent, as Redis propagates them, so
/// their increments sum to 3.5 again, and the removals ZREMRANGEBYSCORE,
/// ZPOPMAX and ZREM made hold; the sorted-set write paths record a removal
/// as the hash ones do, so ZADD's new set holds and a SET with NX after ZADD
/// with XX, ZREM, ZPOPMIN or ZREMRANGEBYSCORE holds its value.
#[cfg(target_os = "linux")]
#[test]
fn firn_replays_the_value_types_from_its_append_only_file_with_hashes_and_sorted_sets() {
    let program = firn();
    let name = "replay-hash-zset-types.aof";
    let child = program.spawn_on_route(true, &[b"0", b"1", name.as_bytes()]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the first client's waits");
    // HSETNX must find h.f already present and refuse to replace it.
    client
        .write_all(&resp(&["HSET", "h", "f", "v"]))
        .expect("seed the hash field");
    expect_replies(&mut client, b":1\r\n", "the existing hash field");
    let mut batch = Vec::new();
    for request in [
        vec!["HINCRBYFLOAT", "h", "r", "0.1"],
        vec!["HINCRBYFLOAT", "h", "r", "0.2"],
        vec!["HSET", "h", "gone", "1"],
        vec!["HDEL", "h", "gone"],
        vec!["HSETNX", "h", "f", "w"],
        vec!["SET", "gone:hset", "old", "PXAT", "1"],
        vec!["HSET", "gone:hset", "f", "v"],
        vec!["SET", "gone:hsetnx", "old", "PXAT", "1"],
        vec!["HSETNX", "gone:hsetnx", "f", "v"],
        vec!["SET", "gone:hincrby", "old", "PXAT", "1"],
        vec!["HINCRBY", "gone:hincrby", "f", "5"],
        vec!["SET", "gone:hincrbyfloat", "old", "PXAT", "1"],
        vec!["HINCRBYFLOAT", "gone:hincrbyfloat", "f", "1.5"],
        vec!["SET", "gone:hdel", "old", "PXAT", "1"],
        vec!["HDEL", "gone:hdel", "f"],
        vec!["SET", "gone:hdel", "new", "NX"],
        vec!["ZADD", "zi", "INCR", "1.5", "m"],
        vec!["ZINCRBY", "zi", "2", "m"],
        vec!["ZADD", "zr", "1", "a", "2", "b", "3", "c", "4", "d"],
        vec!["ZREMRANGEBYSCORE", "zr", "(1", "2"],
        vec!["ZPOPMAX", "zr"],
        vec!["ZREM", "zr", "a"],
        vec!["SET", "gone:zadd", "old", "PXAT", "1"],
        vec!["ZADD", "gone:zadd", "1", "m"],
        vec!["SET", "gone:zaddxx", "old", "PXAT", "1"],
        vec!["ZADD", "gone:zaddxx", "XX", "1", "m"],
        vec!["SET", "gone:zaddxx", "new", "NX"],
        vec!["SET", "gone:zrem", "old", "PXAT", "1"],
        vec!["ZREM", "gone:zrem", "m"],
        vec!["SET", "gone:zrem", "new", "NX"],
        vec!["SET", "gone:zpopmin", "old", "PXAT", "1"],
        vec!["ZPOPMIN", "gone:zpopmin"],
        vec!["SET", "gone:zpopmin", "new", "NX"],
        vec!["SET", "gone:zremrange", "old", "PXAT", "1"],
        vec!["ZREMRANGEBYSCORE", "gone:zremrange", "-inf", "+inf"],
        vec!["SET", "gone:zremrange", "new", "NX"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("send the changes");
    expect_replies(
        &mut client,
        b"$3\r\n0.1\r\n$3\r\n0.3\r\n:1\r\n:1\r\n:0\r\n+OK\r\n:1\r\n+OK\r\n:1\r\n+OK\r\n:5\r\n+OK\r\n$3\r\n1.5\r\n+OK\r\n:0\r\n+OK\r\n$3\r\n1.5\r\n$3\r\n3.5\r\n:4\r\n:1\r\n*2\r\n$1\r\nd\r\n$1\r\n4\r\n:1\r\n+OK\r\n:1\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n:0\r\n+OK\r\n+OK\r\n*0\r\n+OK\r\n+OK\r\n:0\r\n+OK\r\n",
        "the first run's changes",
    );
    let file = format!("/proc/{}/cwd/{name}", child.id());
    let started = Instant::now();
    let records = loop {
        let records = aof_records(&std::fs::read(&file).unwrap_or_default());
        if records
            .iter()
            .any(|record| record == &["SET", "gone:zremrange", "new", "NX"])
        {
            break records;
        }
        assert!(
            started.elapsed() < Duration::from_secs(5),
            "the file holds {records:?}"
        );
        std::thread::sleep(Duration::from_millis(20));
    };
    for record in [
        &["HSET", "h", "r", "0.1"][..],
        &["HSET", "h", "r", "0.3"],
        &["ZADD", "zi", "INCR", "1.5", "m"],
        &["ZINCRBY", "zi", "2", "m"],
    ] {
        assert!(
            records.iter().any(|held| held == record),
            "{record:?} not in {records:?}"
        );
    }
    assert!(
        records.iter().all(|record| record[0] != "HINCRBYFLOAT"),
        "{records:?}"
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0, "the first run");
    let child = program.spawn_on_route(true, &[b"0", b"1", name.as_bytes()]);
    let port = reported_port(&child);
    let mut client = connect_when_ready(port);
    client
        .set_read_timeout(Some(Duration::from_secs(20)))
        .expect("bound the second client's waits");
    let mut batch = Vec::new();
    for request in [
        vec!["HGET", "h", "r"],
        vec!["HEXISTS", "h", "gone"],
        vec!["HGETALL", "gone:hset"],
        vec!["HGETALL", "gone:hsetnx"],
        vec!["HGETALL", "gone:hincrby"],
        vec!["HGETALL", "gone:hincrbyfloat"],
        vec!["GET", "gone:hdel"],
        vec!["ZSCORE", "zi", "m"],
        vec!["ZRANGE", "zr", "0", "-1", "WITHSCORES"],
        vec!["ZRANGE", "gone:zadd", "0", "-1", "WITHSCORES"],
        vec!["GET", "gone:zaddxx"],
        vec!["GET", "gone:zrem"],
        vec!["GET", "gone:zpopmin"],
        vec!["GET", "gone:zremrange"],
    ] {
        batch.extend(resp(&request));
    }
    client.write_all(&batch).expect("read the replayed values");
    expect_replies(
        &mut client,
        b"$3\r\n0.3\r\n:0\r\n*2\r\n$1\r\nf\r\n$1\r\nv\r\n*2\r\n$1\r\nf\r\n$1\r\nv\r\n*2\r\n$1\r\nf\r\n$1\r\n5\r\n*2\r\n$1\r\nf\r\n$3\r\n1.5\r\n$3\r\nnew\r\n$3\r\n3.5\r\n*2\r\n$1\r\nc\r\n$1\r\n3\r\n*2\r\n$1\r\nm\r\n$1\r\n1\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n$3\r\nnew\r\n",
        "the replayed values",
    );
    drop(client);
    let (status, _) = finished(child);
    assert_eq!(status, 0, "the second run");
}
