import Fixtures.OwnershipAtomic
import Whitefoot.WalkRealizes
import Whitefoot.RaceByEvents

/-!
# Probe for item #1224: the kernel's cost of the first case's realization walk

A temporary probe, removed by the commit after it runs (research record
`LEAN-L4.md`, "Realization for several strands (#1224)"): the machines the
walk of `firstAtomic` passes and its longest execution, natively; the walk
natively, with its controls; and, at most 20 000 machines with the native
walk true, the kernel's check of the walk and of the decidable premises,
timed. It fails the build with its numbers.
-/

namespace OwnFixture

open Kernel

/-- The machines a walk from `m` passes and the steps of its longest
execution. -/
def probeCount (L : Lowered) : Nat → Machine Pt → Nat × Nat
  | 0, _ => (1, 100000)
  | n + 1, m =>
    (nextMachines L ({} : Env).unordered m).foldl
      (fun (acc : Nat × Nat) m' =>
        let r := probeCount L n m'
        (acc.1 + r.1, max acc.2 (r.2 + 1)))
      (1, 0)

/-- The test at each machine of the instance's walk. -/
def probeNode (L : Lowered) (m : Machine Pt) : Bool :=
  checked L m && m.record && realizedAt L cells L.prog L.pr (fun p => some p) Sym.own m

/-- The same test without the realization. -/
def probeBare (L : Lowered) (m : Machine Pt) : Bool :=
  checked L m && m.record

/-- The test at each end: no race by events. -/
def probeLeaf (_ : Unit) (m : Machine Pt) : Bool := !racesE m.trace.toList

open Lean Elab Command in
run_cmd show CommandElabM Unit from do
  let t0 ← IO.monoMsNow
  let r ← pure (probeCount firstAtomic 200 (Machine.start firstAtomic))
  let t1 ← IO.monoMsNow
  let bound := r.2 + 1
  let nodeOk ← pure (walk firstAtomic ({} : Env).unordered (probeNode firstAtomic) (fun _ _ => ()) probeLeaf
    bound () (Machine.start firstAtomic))
  let t2 ← IO.monoMsNow
  let fewer := walk firstAtomic ({} : Env).unordered (probeNode firstAtomic) (fun _ _ => ()) probeLeaf
    (bound - 1) () (Machine.start firstAtomic)
  let bareC := walk atomicC ({} : Env).unordered (probeBare atomicC) (fun _ _ => ()) probeLeaf 60 ()
    (Machine.start atomicC)
  let nodeC := walk atomicC ({} : Env).unordered (probeNode atomicC) (fun _ _ => ()) probeLeaf 60 ()
    (Machine.start atomicC)
  let countC := probeCount atomicC 200 (Machine.start atomicC)
  let stat := staticPremises cells firstAtomic.pr firstAtomic.prog
  let rebound := noReboundHolders cells firstAtomic.pr firstAtomic.prog
  let consts := constantsHeld cells firstAtomic.prog (Machine.start firstAtomic).store
  let b := Syntax.mkNumLit (toString bound)
  let s0 ← IO.monoMsNow
  elabCommand (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in
    example : staticPremises cells firstAtomic.pr firstAtomic.prog = true := by decide +kernel))
  let s1 ← IO.monoMsNow
  elabCommand (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in
    example : noReboundHolders cells firstAtomic.pr firstAtomic.prog = true := by decide +kernel))
  let s2 ← IO.monoMsNow
  let kWalk ←
    if r.1 ≤ 20000 && nodeOk then do
      let k0 ← IO.monoMsNow
      elabCommand (← `(command| set_option Elab.async false in set_option maxHeartbeats 0 in
        example : walk firstAtomic ({} : Env).unordered (probeNode firstAtomic) (fun _ _ => ()) probeLeaf $b ()
            (Machine.start firstAtomic) = true := by decide +kernel))
      let k1 ← IO.monoMsNow
      pure s!"{k1 - k0} ms"
    else pure "skipped"
  throwError m!"probe #1224: machines {r.1}, longest {r.2}, native count {t1 - t0} ms; native walk \
    {nodeOk} in {t2 - t1} ms, with one step fewer {fewer}; atomicC machines {countC.1}, longest {countC.2}, \
    bare walk {bareC}, realization walk {nodeC}; static {stat}, rebound {rebound}, constants {consts}; \
    kernel static {s1 - s0} ms, kernel rebound {s2 - s1} ms, kernel walk {kWalk}"

end OwnFixture
