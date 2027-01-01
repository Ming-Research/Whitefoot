import Fixtures.HostSamples

namespace Kernel.ReadProgram.Fixtures.HostNativeTesting
open HostReplay

#eval HostSamples.samples ["run-sysarg-count-and-get", "run-sysout-redirect-same-sink-order"] fun inv f => do
  if inv.id == "run-sysout-redirect-same-sink-order" then
    let close :: first :: second :: rest := f.observed.calls
      | throw (IO.userError "missing stream writes")
    unless first.args.any (·.name == "output") && second.args.any (·.name == "output") do
      throw (IO.userError "expected two stream writes")
    let swapped := { f.observed with calls := close :: second :: first :: rest }
    HostArguments.refuses inv { f with observed := swapped }
      s!"request mismatch {first.origin} call {first.call} at {reprStr first.point}"
    -- Preserve the factory and file identities and exchange just the two
    -- byte pairs supplied by the subsequent file read.
    let reversed := f.answers.map fun a =>
      let (owners, bytes) := a.writes.span (fun w => !w.identities.isEmpty)
      { a with writes := owners ++ bytes.reverse }
    HostArguments.refuses inv { f with answers := reversed } "request mismatch"

end Kernel.ReadProgram.Fixtures.HostNativeTesting
