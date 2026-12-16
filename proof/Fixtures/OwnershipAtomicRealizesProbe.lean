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

end OwnFixture
