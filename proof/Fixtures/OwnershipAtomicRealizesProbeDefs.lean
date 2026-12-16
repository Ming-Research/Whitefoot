import Fixtures.OwnershipAtomicRealizesWalk

/-! Probe for item #1224, removed after it runs: one subtree of the walk of
`firstAtomic`, chosen natively, whose kernel checks the probes time. -/

namespace OwnFixture

open Kernel

/-- The machine reached from `m` by taking, at each step, the successor of
each index in turn. -/
def probeDescend (L : Lowered) : List Nat → Machine Pt → Machine Pt
  | [], m => m
  | i :: is, m => probeDescend L is ((nextMachines L ({} : Env).unordered m).getD i m)

/-- The machines a walk of `n` steps from `m` passes. -/
def probeSize (L : Lowered) : Nat → Machine Pt → Nat
  | 0, _ => 1
  | n + 1, m => (nextMachines L ({} : Env).unordered m).foldl (fun acc m' => acc + probeSize L n m') 1

/-- The index paths of the machines at depth `d` from `m`. -/
def probeFrontier (L : Lowered) : Nat → Machine Pt → List (List Nat)
  | 0, _ => [[]]
  | d + 1, m =>
    let ns := nextMachines L ({} : Env).unordered m
    (List.range ns.length).flatMap fun i => (probeFrontier L d (ns.getD i m)).map (i :: ·)

/-- The shallowest depth among 4, 6, ..., 24 whose largest subtree passes at
most 300 machines, that subtree's path and its machines. -/
def probeChoice (L : Lowered) : Nat × List Nat × Nat :=
  let pick := [4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24].findSome? fun d =>
    let sized := (probeFrontier L d (Machine.start L)).map fun p =>
      (p, probeSize L (34 - d) (probeDescend L p (Machine.start L)))
    let big := sized.foldl (fun (acc : List Nat × Nat) x => if x.2 > acc.2 then x else acc) ([], 0)
    if big.2 ≤ 300 && 0 < big.2 then some (d, big.1, big.2) else none
  pick.getD (0, [], 0)

end OwnFixture
