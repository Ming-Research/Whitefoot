import Fixtures.OwnershipAtomic
import Whitefoot.WalkRealizes

/-! Probe for item #1224, removed by the commit after it runs: the kernel's
check of `noReboundHolders` of `firstAtomic`, timed. It fails the build with its time. -/

namespace OwnFixture

open Kernel

open Lean Elab Command in
run_cmd show CommandElabM Unit from do
  let s0 ← IO.monoMsNow
  elabCommand (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in
    example : noReboundHolders cells firstAtomic.pr firstAtomic.prog = true := by decide +kernel))
  let s1 ← IO.monoMsNow
  throwError m!"probe #1224, kernel rebound: {s1 - s0} ms"

end OwnFixture
