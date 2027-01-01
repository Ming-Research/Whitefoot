import Fixtures.HostReader

open Kernel.ReadProgram.Fixtures

#eval HostSamples.samplesWith HostReader.prepare
  ["sysstop-run-lifecycle", "prov6-run-listener-closed-after-exit",
   "wait3-pos-spawn-let", "wait3-pos-spawn-statement"]
