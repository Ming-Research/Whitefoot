import Fixtures.SourceInvocation
import Fixtures.HostSamples

namespace Kernel.ReadProgram.Fixtures.HostReaderTesting

/-- Exercise the same projection as the source comparison. The fixture
checks execution after reading, without claiming source acceptance. -/
def prepare : HostSamples.Prepare := fun id program arrange => do
  let start ← IO.monoMsNow
  let reading ← IO.ofExcept ((readParallel (ReadProgram.inputs program none 64) program).mapError
    fun errors => s!"{id}: unread bodies: {reprStr errors}")
  let inv ← IO.ofExcept (HostReplay.Invocation.ofReading id reading arrange)
  let stop ← IO.monoMsNow
  IO.println s!"{id}: parallel reading {stop-start} ms, {reading.code.sites.length} sites"
  return inv

#eval HostSamples.samplesWith prepare
  ["run-sysarg-count-and-get", "systime-run-deadline-ends-accept", "run-sysout-redirect-same-sink-order"]

end Kernel.ReadProgram.Fixtures.HostReaderTesting
