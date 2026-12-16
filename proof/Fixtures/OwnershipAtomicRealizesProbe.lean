import Fixtures.OwnershipAtomicRealizesProbeDefs

/-! Probe for item #1224, removed after it runs: the sizes of the walk's
subtrees by depth, natively. -/

namespace OwnFixture

open Kernel

open Lean Elab Command in
run_cmd show CommandElabM Unit from do
  for d in [4, 8, 12, 16, 20] do
    let fr := probeFrontier firstAtomic d (Machine.start firstAtomic)
    let sizes := fr.map fun p => probeSize firstAtomic (34 - d) (probeDescend firstAtomic p (Machine.start firstAtomic))
    logError m!"probe #1224 depth {d}: {fr.length} subtrees, largest {sizes.foldl max 0}, total {sizes.foldl (· + ·) 0}"
  let c := probeChoice firstAtomic
  logError m!"probe #1224 chosen: depth {c.1}, path {c.2.1}, machines {c.2.2}"
  let wrongValue : Lowered := { firstAtomic with
    patch := [((0, 6), patchRow (fun _ v => match v with
      | .owned (.int 64 false 1) => .owned (u 3)
      | v => v) id)] }
  let elsewhere : Lowered := patched firstAtomic (0, 3) fun
    | .share o _ n => .share o (Place.binding ([], 0) cellM) n
    | c => c
  for (name, L) in [("wrongValue", wrongValue), ("elsewhere", elsewhere)] do
    let bare := walk L ({} : Env).unordered (fun m => envFree L m && m.record) (fun _ _ => ()) raceFreeEnd 34 ()
      (Machine.start L)
    let real := walk L ({} : Env).unordered (realizedTest L) (fun _ _ => ()) raceFreeEnd 34 () (Machine.start L)
    let r := checkWalk L
    logError m!"probe #1224 control {name}: bare {bare}, realization {real}, machines {probeSize L 34 (Machine.start L)}, findings {(r.findings.map (·.1)).eraseDups}"

end OwnFixture
