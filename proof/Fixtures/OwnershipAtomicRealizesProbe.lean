import Fixtures.OwnershipAtomicRealizesProbeDefs

/-! Probe for item #1224, removed after it runs: the walk of `firstAtomic`
natively, with its controls. It fails the build with its numbers. -/

namespace OwnFixture

open Kernel

open Lean Elab Command in
run_cmd show CommandElabM Unit from do
  let t0 ← IO.monoMsNow
  let r ← pure (probeCount firstAtomic 200 (Machine.start firstAtomic))
  let t1 ← IO.monoMsNow
  let bound := r.2 + 1
  let nodeOk ← pure (walk firstAtomic ({} : Env).unordered (probeNode firstAtomic) (fun _ _ => ()) probeLeaf
    bound () (Machine.start firstAtomic))
  let t2 ← IO.monoMsNow
  let bareOk ← pure (walk firstAtomic ({} : Env).unordered (probeBare firstAtomic) (fun _ _ => ()) probeLeaf
    bound () (Machine.start firstAtomic))
  let t3 ← IO.monoMsNow
  let fewer := walk firstAtomic ({} : Env).unordered (probeNode firstAtomic) (fun _ _ => ()) probeLeaf
    (bound - 1) () (Machine.start firstAtomic)
  logError m!"probe #1224 A: machines {r.1}, longest {r.2}, count {t1 - t0} ms"
  logError m!"probe #1224 B: walk {nodeOk} in {t2 - t1} ms, bare walk {bareOk} in {t3 - t2} ms, one step fewer {fewer}"
  let bareC := walk atomicC ({} : Env).unordered (probeBare atomicC) (fun _ _ => ()) probeLeaf 60 ()
    (Machine.start atomicC)
  let nodeC := walk atomicC ({} : Env).unordered (probeNode atomicC) (fun _ _ => ()) probeLeaf 60 ()
    (Machine.start atomicC)
  logError m!"probe #1224 C: atomicC bare walk {bareC}, realization walk {nodeC}"
  let stat := staticPremises cells firstAtomic.pr firstAtomic.prog
  let rebound := noReboundHolders cells firstAtomic.pr firstAtomic.prog
  let consts := constantsHeld cells firstAtomic.prog (Machine.start firstAtomic).store
  logError m!"probe #1224 D: static {stat}, rebound {rebound}, constants {consts}"

end OwnFixture
