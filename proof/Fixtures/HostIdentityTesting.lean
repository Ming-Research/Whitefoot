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

end Kernel.ReadProgram.Fixtures.HostIdentityTesting
