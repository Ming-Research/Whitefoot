import Fixtures.HostProcess
import Fixtures.HostArguments

namespace Kernel.ReadProgram.Fixtures.HostSamples
open HostReplay

abbrev Prepare := String → SourceProgram → Conformance.Arrangement → IO HostReplay.Invocation

private def check (prepare : Prepare) (inspect : HostReplay.Invocation → Frozen → IO Unit) (exe : String) (c : Conformance.Case) : IO Unit := do
  let source ← IO.FS.readFile s!"../{c.source}"
  let inv ← prepare c.id (HostRunSource.fromCase source) (c.arrange.getD {})
  let start ← IO.monoMsNow
  let record ← Native.run exe inv 10000
  let generated ← IO.monoMsNow
  let again ← HostReplay.verify inv record
  let verified ← IO.monoMsNow
  IO.println s!"{c.id}: generation {generated-start} ms, replay {verified-generated} ms"
  inspect inv again
  let some expected := c.exit | throw (IO.userError "missing comparison")
  IO.ofExcept (compareExit c.id expected again)
  IO.println s!"{c.id}: {again.steps} steps, {again.repeated} repeated, {again.answers.size} replies"
  if c.id == "run-sysarg-count-and-get" then
    let some args := inv.arrange.argv | throw (IO.userError "missing argv")
    let short := { inv with arrange := { inv.arrange with argv := some args.dropLast } }
    let other ← HostReplay.verify short (← Native.run exe short 10000)
    unless other.exit == 10 do throw (IO.userError s!"short argv exit {other.exit}")
  if c.id == "run-sysout-redirect-same-sink-order" then
    let bytes := again.answers.toList.flatMap fun a => a.writes.filterMap fun w =>
      match w.value with
      | .int 8 false n => some n.toNat
      | _ => none
    unless bytes == [65,65,66,66] do throw (IO.userError s!"read back {bytes}")
    let split := { inv with arrange := { inv.arrange with stderr := some "separate" } }
    let other ← HostReplay.verify split (← Native.run exe split 10000)
    unless other.exit == 12 do throw (IO.userError s!"split stream exit {other.exit}")

def withHost (useHost : String → IO Unit) : IO Unit := IO.FS.withTempDir fun dir => do
  let out ← IO.FS.realPath dir
  let build ← IO.Process.output {
    cmd := "make", args := #["-C", "../compiler", "-f", "../proof/host.mk", "CC=clang", s!"COMPLETION_TMP={out}", "lean-host"] }
  unless build.exitCode == 0 do throw (IO.userError build.stderr)
  let exe := out / "lean-host"
  useHost exe.toString

def samplesWith (prepare : Prepare) (ids : List String)
    (inspect : HostReplay.Invocation → Frozen → IO Unit := fun _ _ => pure ()) : IO Unit := withHost fun exe => do
  let cases ← IO.ofExcept (← Conformance.load)
  let mut errors := #[]
  for id in ids do
    let some c := cases.find? (·.id == id) | throw (IO.userError s!"missing {id}")
    try check prepare inspect exe c
    catch e => errors := errors.push s!"{id}: {e}"
  unless errors.isEmpty do throw (IO.userError (String.intercalate "\n" errors.toList))

def samples (ids : List String)
    (inspect : HostReplay.Invocation → Frozen → IO Unit := fun _ _ => pure ()) : IO Unit :=
  samplesWith HostArguments.invocationOf ids inspect

end Kernel.ReadProgram.Fixtures.HostSamples
