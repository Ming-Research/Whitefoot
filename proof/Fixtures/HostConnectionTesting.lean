import Fixtures.HostSamples

/-! An accept and a receive that wait while the same program's other context
connects and sends. A host that answered them at submission would never
let the client run. -/

namespace Kernel.ReadProgram.Fixtures.HostConnectionTesting
open HostReplay

private def exchange := HostRunSource.fromCase "
fn send_pair(factory: std::io::HandleFactory, address: std::net::SocketAddress) -> sent: u8 pure waits {
  let buffer = slots_new::<u8, 2>();
  place_back(window: &buffer, value: 42_u8);
  place_back(window: &buffer, value: 42_u8);
  let bytes = &buffer[0_u64..2_u64];
  let none = None<std::time::Instant>();
  let sent = 0_u8;
  let connect_cancel = std::time::cancel_never();
  let connected = std::net::tcp_connect(factory: &factory, address: &address, deadline: none, cancel: &connect_cancel);
  std::time::close_cancel_watch(watch: move connect_cancel);
  match move connected {
    Ok(value: link) => {
      let send_cancel = std::time::cancel_never();
      let outcome = std::net::send_once(send: &link.send, source: bytes, start: 0_u64, end: 2_u64, deadline: none, cancel: &send_cancel);
      std::time::close_cancel_watch(watch: move send_cancel);
      match outcome {
        Ok(value: next) => {
          if next == 2_u64 {
            set sent = 1_u8;
          }
        }
        Err(error: problem) => {
        }
      }
      let std::net::TcpConnection(receive: receive, send: send) = move link;
      std::net::close_receive(factory: &factory, receive: move receive);
      std::net::close_send(factory: &factory, send: move send);
    }
    Err(error: problem) => {
    }
  }
  return sent;
}

fn receive_pair(factory: &std::io::HandleFactory, listener: &std::net::TcpListener) -> got: u8 writes(factory), writes(listener) waits {
  let buffer = slots_new::<u8, 2>();
  place_back(window: &buffer, value: 0_u8);
  place_back(window: &buffer, value: 0_u8);
  let window = &buffer[0_u64..2_u64];
  let none = None<std::time::Instant>();
  let got = 0_u8;
  let accept_cancel = std::time::cancel_never();
  let accepted = std::net::tcp_accept(factory: factory, listener: listener, deadline: none, cancel: &accept_cancel);
  std::time::close_cancel_watch(watch: move accept_cancel);
  match move accepted {
    Ok(value: arrival) => {
      let std::net::AcceptedConnection(connection: server, peer: peer) = move arrival;
      let receive_cancel = std::time::cancel_never();
      let outcome = std::net::receive_next(receive: &server.receive, destination: window, start: 0_u64, end: 2_u64, deadline: none, cancel: &receive_cancel);
      std::time::close_cancel_watch(watch: move receive_cancel);
      match outcome {
        Ok(value: endpoint) => {
          if endpoint == 2_u64 {
            let first = window^[0_u64];
            let second = window^[1_u64];
            set got = first +wrap second;
          }
        }
        Err(error: problem) => {
        }
      }
      let std::net::TcpConnection(receive: receive, send: send) = move server;
      std::net::close_receive(factory: factory, receive: move receive);
      std::net::close_send(factory: factory, send: move send);
    }
    Err(error: problem) => {
    }
  }
  return got;
}

fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: cwd, handles: handles, ..) = move inputs;
  let std::fs::Directory(read: rd, write: wr) = move cwd;
  std::fs::close_directory_write(factory: &handles, directory: move wr);
  std::fs::close_directory(factory: &handles, directory: move rd);
  let at = std::net::socket_address_v4(a: 127_u8, b: 0_u8, c: 0_u8, d: 1_u8, port: 0_u16);
  let code = 1_u8;
  match std::net::tcp_listen(factory: &handles, address: &at) {
    Ok(value: listener) => {
      match std::net::listener_address(listener: &listener) {
        Ok(value: bound) => {
          let shared = std::io::factory_share(factory: &handles);
          let sent = spawn send_pair(factory: move shared, address: move bound);
          let got = receive_pair(factory: &handles, listener: &listener);
          set code = got +wrap sent;
        }
        Err(error: problem) => {
        }
      }
      std::net::close_listener(factory: &handles, listener: move listener);
    }
    Err(error: problem) => {
    }
  }
  return std::process::exit_status(code: code);
}"

#eval HostSamples.withHost fun exe => do
  let inv ← HostArguments.invocationOf "accept-receive-wait" exchange {}
  let f ← HostReplay.verify inv (← Native.run exe inv 2000)
  unless f.exit == 85 do throw (IO.userError s!"exchange exit {f.exit}")
  let position := fun (name : String) => f.observed.calls.findIdx? (HostArguments.callName inv · == some name)
  let some accept := position "tcp_accept" | throw (IO.userError "no accept")
  let some connect := position "tcp_connect" | throw (IO.userError "no connect")
  unless accept < connect do throw (IO.userError "the accept did not wait for its client")

end Kernel.ReadProgram.Fixtures.HostConnectionTesting
