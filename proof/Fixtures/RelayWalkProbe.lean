import Whitefoot.RelayWalk
import Whitefoot.FirstCaseSchedules

/-!
# A measurement for item #1197's research, not a check

Counts natively the machines the relay case's walk passes and its longest
execution, times the kernel's check of the walk where the count is at most
20 000, and finds the first schedule that reaches the root context's write
while the started context waits; it reports the numbers as an error, so one
run of the proof check returns them. It is removed once the numbers are in
`research/investigations/places-and-progress/FIRST-CASE.md`.
-/

namespace RelayWalkProbe

open Kernel Lean Elab Command

/-- The machines the walk passes, up to a cap, and its longest execution. -/
def walkSize (cap : Nat) : Nat → Machine SourcePt → Nat × Nat
  | 0, _ => (1, 0)
  | n + 1, m =>
    (nextMachines relayCode ({} : Env).unordered m).foldl (fun (acc : Nat × Nat) m' =>
      if acc.1 > cap then acc
      else
        let r := walkSize cap n m'
        (acc.1 + r.1, max acc.2 (r.2 + 1))) (1, 0)

/-- The first schedule of `a` root steps, `b` steps of the started context
and `k` root steps that reaches a machine passing `metAt` with two frames. -/
def firstMet : Option (Nat × Nat × Nat) :=
  (List.range 14).findSome? fun a => (List.range 8).findSome? fun b => (List.range 10).findSome? fun k =>
    match stepsAlong relayCode firstCaseEnv (List.replicate a [] ++ List.replicate b [0] ++ List.replicate k [])
        (Machine.start relayCode) with
    | some m => if metAt relayCode firstCaseEnv 2 m then some (a, b, k) else none
    | none => none

#eval show CommandElabM Unit from do
  let t0 ← IO.monoMsNow
  let size ← IO.lazyPure fun _ => walkSize 200000 relayWalkSteps (Machine.start relayCode)
  let native ← IO.lazyPure fun _ => if size.1 ≤ 200000 then toString relayWalkB else "not run"
  let t1 ← IO.monoMsNow
  let met ← IO.lazyPure fun _ => firstMet
  let kernel ←
    if size.1 ≤ 20000 then do
      let k0 ← IO.monoMsNow
      elabCommand (← `(theorem relayWalkProbe : relayWalkB = true := by decide +kernel))
      let k1 ← IO.monoMsNow
      pure s!"{k1 - k0} ms"
    else pure "skipped"
  throwError s!"relay walk: {size.1} machines, longest {size.2} steps, native walk {native} in {t1 - t0} ms, kernel {kernel}; first met schedule {met}"

end RelayWalkProbe
