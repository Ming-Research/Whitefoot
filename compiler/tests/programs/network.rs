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
#[cfg(unix)]
use super::support::{
    compile_and_run, compile_program_without_overlap, emitted_function, program_permission_ledger,
};
use crate::support::{Seen, retry_interrupted};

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

/// Connects after the server published the bound listener's port.
fn connect_to_listener(port: u16) -> TcpStream {
    connect_to_listening_address(SocketAddr::from(([127, 0, 0, 1], port)))
}

fn connect_to_listening_address(address: SocketAddr) -> TcpStream {
    connect_to_listening_address_using(address, TcpStream::connect_timeout)
}

fn connect_to_listening_address_using(
    address: SocketAddr,
    connect: impl FnOnce(&SocketAddr, Duration) -> std::io::Result<TcpStream>,
) -> TcpStream {
    // The standard library waits for the nonblocking connect on the same
    // socket. A fresh connect after an ambiguous outcome could create a
    // second peer for a server that already accepted the first one.
    bounded_stream(
        connect(&address, Duration::from_secs(20))
            .unwrap_or_else(|error| panic!("connect to program at {address} failed: {error}")),
    )
}

#[test]
fn a_connect_timeout_after_the_handshake_does_not_start_another_connection() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("listen for the readiness regression");
    let address = listener.local_addr().expect("the listener's address");
    let mut attempts = 0;
    let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        connect_to_listening_address_using(address, |address, timeout| {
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
    let mut accepted = accept_when_ready(&listener);
    assert_eq!(
        retry_interrupted(|| accepted.read(&mut [0_u8; 1])).expect("read the abandoned connection"),
        0,
        "the admitted connection was abandoned before the timeout was reported"
    );
    assert_eq!(
        listener.accept().unwrap_err().kind(),
        std::io::ErrorKind::WouldBlock
    );
}

#[cfg(target_os = "linux")]
#[test]
fn a_signal_during_the_connect_wait_keeps_the_socket_and_deadline() {
    const CONTROL: &str = "WHITEFOOT_TEST_CONNECT_SIGNAL_CHILD";
    if std::env::var_os(CONTROL).is_some() {
        let listener = TcpListener::bind("127.0.0.1:0").expect("listen for the signal control");
        let mut peer = connect_to_listening_address(listener.local_addr().unwrap());
        let mut accepted = accept_when_ready(&listener);
        assert_eq!(accepted.peer_addr().unwrap(), peer.local_addr().unwrap());
        peer.write_all(b"same peer")
            .expect("write through the connected socket");
        let mut received = [0; 9];
        accepted
            .read_exact(&mut received)
            .expect("read the connected peer's bytes");
        assert_eq!(&received, b"same peer");
        assert_eq!(
            listener.accept().unwrap_err().kind(),
            std::io::ErrorKind::WouldBlock
        );
        return;
    }

    let directory = super::support::fixture_directory();
    let source = directory.write(
        b"tcp_connect_signal.c",
        include_bytes!("../../../tests/programs/tcp_connect_signal.c"),
    );
    let mut clang = crate::support::clang();
    let compiled = crate::support::run_command(
        clang
            .current_dir(directory.path())
            .args([
                "-std=c11", "-Wall", "-Wextra", "-Werror", "-shared", "-fPIC", "-pthread",
            ])
            .arg(source)
            .args(["-ldl", "-o", "tcp_connect_signal.so"]),
    );
    assert!(compiled.status.success(), "{compiled:?}");
    let module = module_path!()
        .split_once("::")
        .expect("integration test module")
        .1;
    let test = format!("{module}::a_signal_during_the_connect_wait_keeps_the_socket_and_deadline");
    let child = crate::support::run_command(
        std::process::Command::new(std::env::current_exe().expect("test executable"))
            .current_dir(directory.path())
            .env(CONTROL, "1")
            .env("LD_PRELOAD", "./tcp_connect_signal.so")
            .args(["--exact", &test, "--nocapture"]),
    );
    assert!(child.status.success(), "{child:?}");
    let trace = String::from_utf8(child.stderr).expect("signal control trace");
    assert_eq!(
        trace
            .lines()
            .filter(|line| *line == "connect signal control: connect")
            .count(),
        1,
        "{trace}"
    );
    assert!(
        trace.contains("connect signal control: poll interrupted by signal"),
        "{trace}"
    );
    assert!(
        trace.contains("connect signal control: resumed original socket"),
        "{trace}"
    );
    assert!(
        trace.contains("connect signal control: accept interrupted before dequeue"),
        "{trace}"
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

fn accept_when_ready(listener: &TcpListener) -> TcpStream {
    listener
        .set_nonblocking(true)
        .expect("bound listener acceptance");
    bounded_stream(
        accept_until(
            Instant::now() + Duration::from_secs(20),
            || listener.accept(),
            || {},
        )
        .unwrap_or_else(|error| panic!("client did not connect within the test deadline: {error}")),
    )
}

fn accept_until<T>(
    deadline: Instant,
    mut accept: impl FnMut() -> std::io::Result<(T, SocketAddr)>,
    mut check_pending: impl FnMut(),
) -> std::io::Result<T> {
    loop {
        if Instant::now() >= deadline {
            return Err(std::io::ErrorKind::TimedOut.into());
        }
        match accept() {
            Ok((stream, _)) => return Ok(stream),
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => check_pending(),
            Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
                check_pending();
                let remaining = deadline.saturating_duration_since(Instant::now());
                std::thread::sleep(Duration::from_millis(10).min(remaining));
            }
            Err(error) => return Err(error),
        }
    }
}

#[test]
fn interrupted_accept_keeps_the_original_listener_and_deadline() {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind listener");
    listener.set_nonblocking(true).expect("bound acceptance");
    let peer = connect_to_listening_address(listener.local_addr().expect("listener address"));
    let mut attempts = 0;
    let accepted = accept_until(
        Instant::now() + Duration::from_secs(2),
        || {
            attempts += 1;
            if attempts == 1 {
                return Err(std::io::ErrorKind::Interrupted.into());
            }
            listener.accept()
        },
        || {},
    )
    .expect("admit the original pending peer");
    assert_eq!(attempts, 2);
    assert_eq!(accepted.peer_addr().unwrap(), peer.local_addr().unwrap());
    assert_eq!(
        listener.accept().unwrap_err().kind(),
        std::io::ErrorKind::WouldBlock
    );

    let mut attempts = 0;
    let result = accept_until::<TcpStream>(
        Instant::now(),
        || {
            attempts += 1;
            Err(std::io::ErrorKind::Interrupted.into())
        },
        || {},
    );
    assert_eq!(result.unwrap_err().kind(), std::io::ErrorKind::TimedOut);
    assert_eq!(attempts, 0);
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
    let mut stream = connect_to_listener(port);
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
        // (design/decisions/runtime/waiting-contexts.md); nothing calls a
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
        let mut stream = connect_to_listener(port);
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
        let held_port = held
            .local_addr()
            .expect("the held listener's address")
            .port();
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
        let mut stream = connect_to_listening_address(SocketAddr::from(([127, 0, 0, 1], reported)));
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
        let held_port = held
            .local_addr()
            .expect("the held listener's address")
            .port();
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
        let mut stream = connect_to_listening_address(SocketAddr::new(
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
        let mut stream = connect_to_listening_address(expected);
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
        let mut stream = connect_to_listener(port);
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
            let mut stream = connect_to_listener(port);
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

/// [PAR-2, WAIT-1] the loop that serves the peers holds a waiting call, so its
/// iterations are not overlapped.
#[cfg(unix)]
#[test]
fn the_fanout_loop_waits_and_is_not_overlapped() {
    let ledger = program_permission_ledger("tcp_fanout.wf");
    assert!(
        ledger
            .iter()
            .any(|line| line.starts_with("PAR-2 `for ( served in ")
                && line.ends_with(": not granted: a member may wait")),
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
        let child = program.spawn_on_route_with(native_ring, &[("WF_WORKERS", "3")], &[b"0"]);
        let port = reported_port(&child);
        let mut streams = (0..4_u8)
            .map(|_| connect_to_listener(port))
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
            .map(|_| connect_to_listener(port))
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
        let child =
            program.spawn_on_route_with(true, &[("WF_DRIVERS", "4")], &[b"0", count.as_bytes()]);
        let port = reported_port(&child);
        let mut streams = (0..PEERS)
            .map(|_| connect_to_listener(port))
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
                let stream = accept_until(
                    deadline,
                    || listener.accept(),
                    || {
                        assert!(
                            child.try_wait().expect("check the child").is_none(),
                            "the program exited before connecting"
                        );
                    },
                )
                .expect("accept an ordinary connection");
                stream
                    .set_nonblocking(false)
                    .expect("blocking accepted socket");
                stream
                    .set_read_timeout(Some(Duration::from_secs(20)))
                    .expect("bound peer reads");
                stream
                    .set_write_timeout(Some(Duration::from_secs(20)))
                    .expect("bound peer writes");
                stream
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
