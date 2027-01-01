import Fixtures.HostSamples

#eval Kernel.ReadProgram.Fixtures.HostSamples.samples
  ["systime-run-reads-and-sleep", "cancel-run-fired-before-wait", "cancel-run-never-is-independent"]

namespace Kernel.ReadProgram.Fixtures.HostSleepTesting
open HostReplay

private def during := HostRunSource.fromCase "
fn fire(source: std::time::CancelSource) -> result: unit pure waits {
  std::time::cancel_fire(source: &source);
  std::time::close_cancel_source(source: move source);
  return unit;
}
fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: cwd, handles: handles, clock: clock, ..) = move inputs;
  let std::fs::Directory(read: rd, write: wr) = move cwd;
  std::fs::close_directory_write(factory: &handles, directory: move wr);
  std::fs::close_directory(factory: &handles, directory: move rd);
  let source = std::time::cancel_source();
  let watch = std::time::cancel_watch(source: &source);
  let start = std::time::now(clock: &clock);
  let future = std::time::instant_after(instant: start, nanoseconds: 3000000000_u64);
  spawn fire(source: move source);
  let outcome = std::time::sleep_until(deadline: future, cancel: &watch);
  std::time::close_cancel_watch(watch: move watch);
  match outcome {
    Ok(value: elapsed) => { return std::process::exit_status(code: 1_u8); }
    Err(error: cancelled) => { return std::process::exit_status(code: 0_u8); }
  }
}"

#eval HostSamples.withHost fun exe => do
  let inv ← HostArguments.invocationOf "cancel-during-sleep" during {}
  let f ← HostReplay.verify inv (← Native.run exe inv 1000)
  let [sleep] := f.observed.calls.filter (·.cancellation.isSome)
    | throw (IO.userError "expected one watched call")
  unless sleep.cancellation.map Prod.snd == some false && f.exit == 0 do
    throw (IO.userError "expected cancellation after sleep submission")

end Kernel.ReadProgram.Fixtures.HostSleepTesting
