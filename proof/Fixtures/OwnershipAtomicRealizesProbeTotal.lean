import Fixtures.OwnershipAtomicRealizesWalk

/-! Probe for item #1224, removed after it runs: the kernel's check of the
top of the walk and of each of its 102 subtrees, one after another in one
process, each timed, with the six files of subtree theorems left out of the
build so that they do not run beside it. -/

namespace OwnFixture

open Kernel

open Lean Elab Command in
run_cmd show CommandElabM Unit from do
  let t0 ← IO.monoMsNow
  elabCommand (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in
    example : walkTop firstAtomic ({} : Env).unordered (realizedTest firstAtomic) raceFreeEnd firstAtomicFrontier 16 []
      (Machine.start firstAtomic) = true := by decide +kernel))
  let t1 ← IO.monoMsNow
  let mut total := 0
  let mut most := 0
  let mut slices : Array Nat := #[0, 0, 0, 0, 0, 0]
  for k in [0:102] do
    let kk := Syntax.mkNumLit (toString k)
    let s0 ← IO.monoMsNow
    elabCommand (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in
      example : firstAtomicSubtree $kk = true := by decide +kernel))
    let s1 ← IO.monoMsNow
    total := total + (s1 - s0)
    most := max most (s1 - s0)
    slices := slices.modify (k / 17) (· + (s1 - s0))
  logError m!"probe #1224 walk: top {t1 - t0} ms; 102 subtrees {total} ms in all, the longest {most} ms; by file {slices}"

end OwnFixture
