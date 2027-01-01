import Fixtures.HostSamples
import Fixtures.HostTransport

namespace Kernel.ReadProgram.Fixtures.HostIdentityTesting
open HostReplay

#eval HostSamples.samples ["decision-cell-run-winners"] fun _ f => do
  unless f.entry.isEmpty && f.repeated > 0 && f.repeated < f.steps do
    throw (IO.userError s!"expected a shared prefix, got {f.repeated} of {f.steps}")

#eval HostSamples.withHost fun exe => do
  let inv ← HostArguments.invocationOf "two-statuses" (HostRunSource.fromCase HostTransport.statuses) {}
  let frozen ← Native.run exe inv 1000
  let again ← HostReplay.verify inv frozen
  let [a, b] := again.answers.toList | throw (IO.userError "expected two replies")
  let [first] := a.result.identities | throw (IO.userError "first identity")
  let [second] := b.result.identities | throw (IO.userError "second identity")
  unless first.id != second.id && again.exit == 3 &&
      again.observed.returned == [.owned (labelled first.id)] do
    throw (IO.userError "wrong returned status")
  let swapped := { frozen.observed with returned := [.owned (labelled second.id)] }
  HostArguments.refuses inv { frozen with observed := swapped }
    s!"returned source mismatch, actual [{first.id}], recorded [{second.id}]"
  HostArguments.refuses inv { frozen with exit := 7 } "reported exit mismatch"

private def borrowed := HostRunSource.fromCase "
fn main(inputs: std::process::Inputs) -> status: std::process::ExitStatus pure waits {
  let std::process::Inputs(args: args, cwd: cwd, handles: handles, ..) = move inputs;
  let std::fs::Directory(read: rd, write: wr) = move cwd;
  std::fs::close_directory_write(factory: &handles, directory: move wr);
  std::fs::close_directory(factory: &handles, directory: move rd);
  match std::text::arg_get(args: &args, position: 1_u64) {
    Ok(value: a) => {
      match std::text::arg_get(args: &args, position: 2_u64) {
        Ok(value: b) => {
          let first = move a;
          let second = move b;
          let n = std::text::host_bytes_len(value: &second);
          let m = std::text::host_bytes_len(value: &first);
          if n == m { return std::process::exit_status(code: 0_u8); }
          return std::process::exit_status(code: 1_u8);
        }
        Err(error: e) => { return std::process::exit_status(code: 2_u8); }
      }
    }
    Err(error: e) => { return std::process::exit_status(code: 3_u8); }
  }
}
"

private def replaceBorrow (r : Request SourcePt) (actual recorded : Nat) :
    IO (Request SourcePt) := do
  let [arg] := r.args | throw (IO.userError "expected one argument")
  let [(p, some (.owned v))] := arg.contents | throw (IO.userError "expected one referent")
  unless v == labelled actual do throw (IO.userError "wrong borrowed identity")
  -- Keep the reference, its reached place and the call itself unchanged.
  return { r with args := [{ arg with contents := [(p, some (.owned (labelled recorded)))] }] }

#eval HostSamples.withHost fun exe => do
  let base ← HostArguments.invocationOf "borrow-after-move" borrowed {}
  let left : List UInt8 := [97, 98]
  for right in [[99, 100], left] do
    let inv := { base with arrange := { argv := some [.exact [120], .exact left, .exact right] } }
    let frozen ← Native.run exe inv 1000
    let again ← HostReplay.verify inv frozen
    let [_, _, a, b, n, m, _] := again.answers.toList | throw (IO.userError "expected seven replies")
    let [first] := a.result.identities | throw (IO.userError "missing first argument")
    let [second] := b.result.identities | throw (IO.userError "missing second argument")
    unless first.id != second.id && first.definition == some (.bytes left) &&
        second.definition == some (.bytes right) && n.result.value == Owned.int 64 false 2 &&
        m.result.value == Owned.int 64 false 2 && again.exit == 0 do
      throw (IO.userError "wrong string inputs or lengths")
    let [c, d, getA, getB, x, y, done] := frozen.observed.calls
      | throw (IO.userError "expected seven requests")
    let wrongX ← replaceBorrow x second.id first.id
    let wrongY ← replaceBorrow y first.id second.id
    let swapped := { frozen.observed with calls := [c, d, getA, getB, wrongX, wrongY, done] }
    HostArguments.refuses inv { frozen with observed := swapped }
      s!"request mismatch {x.origin} call {x.call} at {reprStr x.point}, sources actual [{second.id}], recorded [{first.id}]"

end Kernel.ReadProgram.Fixtures.HostIdentityTesting
