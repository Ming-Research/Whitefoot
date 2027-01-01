import Fixtures.HostReader

/-! The program's heap readings, at the steps that make its allocations. -/

namespace Kernel.ReadProgram.Fixtures.HostStorageTesting
open HostReplay Prelude

/-- The answers to the heap readings, each with its position. -/
private def readings (inv : HostReplay.Invocation) (f : Frozen) : List (Nat × Int) :=
  f.answers.toList.zipIdx.filterMap fun (a, i) => do
    let call ← f.observed.calls.find? fun r => r.origin == a.origin && r.call == a.call
    guard (HostArguments.callName inv call == some "heap_in_use")
    let .int 64 false n := a.result.value | none
    return (i, n)

/-- A reading that repeats another step's is what a missed allocation or a
missed release gives. A moved allocation counted twice raises one. -/
private def audit (inv : HostReplay.Invocation) (f : Frozen) : IO Unit := do
  let rs := readings inv f
  IO.println s!"{inv.id}: readings {rs.map Prod.snd}"
  if rs.length < 2 then throw (IO.userError s!"{inv.id}: expected heap readings")
  let others := (rs.map Prod.snd).eraseDups
  for (i, n) in rs do
    for wrong in (n + 8) :: others.filter (· != n) do
      let some a := f.answers[i]? | continue
      let answers := f.answers.set! i { a with result := ⟨.int 64 false wrong, []⟩ }
      HostArguments.refuses inv { f with answers } "storage reading mismatch"

#eval HostSamples.samplesWith HostReader.prepare
  ["stor1-pos-empty-window-header", "share1-pos-frozen-release-heap"] audit

end Kernel.ReadProgram.Fixtures.HostStorageTesting
