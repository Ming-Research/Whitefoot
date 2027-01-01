import Fixtures.HostSamples

namespace Kernel.ReadProgram.Fixtures.HostDescriptionTesting
open HostReplay

#eval HostSamples.samples ["io-class-description-run-boundary"]

private def cancelled := HostRunSource.fromCase "
fn main() -> status: std::process::ExitStatus pure {
  let error = std::io::IoError::Cancelled();
  let bytes = array_filled::<u8, 16>(value: 90_u8);
  let destination = &bytes[0_u64..16_u64];
  match std::io::error_copy_description(error: &error, destination: destination, start: 2_u64, end: 11_u64) {
    Ok(value: next) => {
      if next != 11_u64 { return std::process::exit_status(code: 1_u8); }
      if bytes[11_u64] != 90_u8 { return std::process::exit_status(code: 2_u8); }
      return std::process::exit_status(code: 0_u8);
    }
    Err(error: problem) => { return std::process::exit_status(code: 3_u8); }
  }
}
"

#eval HostSamples.withHost fun exe => do
  let inv ← HostArguments.invocationOf "cancelled-description" cancelled {}
  let f ← HostReplay.verify inv (← Native.run exe inv 1000)
  let [copy, _] := f.answers.toList | throw (IO.userError "expected copy and status")
  let bytes := "ZZCancelled".toUTF8.data.toList
  unless f.exit == 0 && copy.writes.map (·.value) == bytes.map (fun b => Owned.int 8 false b.toNat) do
    throw (IO.userError "wrong description or leading bytes")

end Kernel.ReadProgram.Fixtures.HostDescriptionTesting
