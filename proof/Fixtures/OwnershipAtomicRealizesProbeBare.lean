import Fixtures.OwnershipAtomicRealizesProbeDefs

/-! Probe for item #1224, removed after it runs: the kernel's check of the
chosen subtree's walk with the test without the realization and no race at each end, timed. -/

namespace OwnFixture

open Kernel

open Lean Elab Command in
run_cmd show CommandElabM Unit from do
  let c := probeChoice firstAtomic
  let p : TSyntax `term := quote c.2.1
  let n := Syntax.mkNumLit (toString (34 - c.1))
  let s0 ← IO.monoMsNow
  elabCommand (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in
    example : walk firstAtomic ({} : Env).unordered (fun m => envFree firstAtomic m && m.record) (fun _ _ => ()) raceFreeEnd $n ()
      (probeDescend firstAtomic $p (Machine.start firstAtomic)) = true := by decide +kernel))
  let s1 ← IO.monoMsNow
  logError m!"probe #1224 kernel, without the realization: {s1 - s0} ms for {c.2.2} machines"

end OwnFixture
