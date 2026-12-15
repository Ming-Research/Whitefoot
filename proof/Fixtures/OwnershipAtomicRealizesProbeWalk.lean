import Fixtures.OwnershipAtomicRealizesProbeDefs

/-! Probe for item #1224, removed after it runs: the kernel's check of a walk
of `firstAtomic` whose test at each machine is `checked` and the record of its trace, with no race at each end, timed. -/

namespace OwnFixture

open Kernel

open Lean Elab Command in
run_cmd show CommandElabM Unit from do
  let s0 ← IO.monoMsNow
  elabCommand (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in
    example : walk firstAtomic ({} : Env).unordered (probeBare firstAtomic) (fun _ _ => ()) probeLeaf 34 ()
        (Machine.start firstAtomic) = true := by decide +kernel))
  let s1 ← IO.monoMsNow
  throwError m!"probe #1224, kernel walk (checked and recorded, no race at ends): {s1 - s0} ms"

end OwnFixture
