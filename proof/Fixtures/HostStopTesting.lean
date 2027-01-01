import Fixtures.HostReader

namespace Kernel.ReadProgram.Fixtures.HostStopTesting
open HostReplay

#eval HostSamples.samplesWith HostReader.prepare
  ["sysstop-run-lifecycle", "prov6-run-listener-closed-after-exit"]

#eval HostSamples.samplesWith HostReader.prepare
    ["wait3-pos-spawn-let", "wait3-pos-spawn-statement"] fun inv f => do
  let changed := f.answers.map fun a =>
    let identities := a.result.identities.map fun i =>
      if i.leaf.typeName == "std::io::HandleFactory" then
        { i with definition := some (.resource (i.id + 1)) }
      else i
    { a with result := { a.result with identities } }
  HostArguments.refuses inv { f with answers := changed } "factory budget mismatch"

end Kernel.ReadProgram.Fixtures.HostStopTesting
