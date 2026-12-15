import Fixtures.OwnershipAtomic
import Whitefoot.WalkRealizes
import Whitefoot.RaceByEvents

/-! Probe for item #1224, removed after it runs: the tests its probes share. -/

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

end OwnFixture
