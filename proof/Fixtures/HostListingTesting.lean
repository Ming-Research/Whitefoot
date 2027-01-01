import Fixtures.HostSamples

namespace Kernel.ReadProgram.Fixtures.HostListingTesting
open HostReplay

private def listing := HostRunSource.fromCase "
fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(cwd: cwd, handles: handles, ..) = move inputs;
  let std::fs::Directory(read: rd, write: wr) = move cwd;
  std::fs::close_directory_write(factory: &handles, directory: move wr);
  let code = 1_u8;
  match std::fs::open_directory_source(factory: &handles, directory: &rd) {
    Ok(value: list) => {
      let bytes = array_filled::<u8, 256>(value: 99_u8);
      let (outcome, next, entries) = std::fs::directory_next(source: &list, destination: &bytes[0_u64..256_u64], start: 1_u64, end: 256_u64);
      let (last, stop, remaining) = std::fs::directory_next(source: &list, destination: &bytes[0_u64..256_u64], start: 7_u64, end: 256_u64);
      std::fs::close_directory_source(factory: &handles, source: move list);
      set code = 0_u8;
      if next != 5_u64 { set code = 2_u8; }
      if entries != 1_u64 { set code = 3_u8; }
      if stop != 7_u64 { set code = 4_u8; }
      if remaining != 0_u64 { set code = 5_u8; }
      if bytes[0_u64] != 99_u8 { set code = 6_u8; }
      if bytes[4_u64] != 97_u8 { set code = 7_u8; }
      if bytes[5_u64] != 99_u8 { set code = 8_u8; }
    }
    Err(error: problem) => {}
  }
  std::fs::close_directory(factory: &handles, directory: move rd);
  return std::process::exit_status(code: code);
}"

#eval HostSamples.withHost fun exe => do
  let inv ← HostArguments.invocationOf "one-entry" listing { files := [([97], .file (.exact []))] }
  let f ← HostReplay.verify inv (← Native.run exe inv 1000)
  let batches := f.answers.toList.filter fun a => match a.result.value with
    | .agg false 0 (.full _ (.full _ (.full _ .nil))) => true
    | _ => false
  let [first, last] := batches | throw (IO.userError "expected two directory batches")
  unless first.result.value == pack [pack [.unit] Prelude.okTag, .int 64 false 5, .int 64 false 1] &&
      last.result.value == pack [pack [pack []] Prelude.errTag, .int 64 false 7, .int 64 false 0] &&
      f.exit == 0 do throw (IO.userError "wrong directory status, window or entry count")

  let corrupt := fun (value : Owned) =>
    { f with answers := f.answers.map fun a =>
        if a.origin == first.origin && a.call == first.call then
          { a with result := ⟨value, []⟩ }
        else a }
  HostArguments.refuses inv (corrupt (pack [pack [.unit] Prelude.okTag, .int 64 false 5]))
    "host result count"
  HostArguments.refuses inv (corrupt (pack [pack [.unit] Prelude.okTag, .int 64 false 5, .unit]))
    "ill-typed input"

end Kernel.ReadProgram.Fixtures.HostListingTesting
