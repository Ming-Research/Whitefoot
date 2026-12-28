import Fixtures.SecondCaseJoint

/-!
# What the local evidence of the second program refuses

Each control changes one thing the evidence at a machine reads and asks the
check of that machine again. The same check passes with nothing changed, so
the change is what it refuses. The controls of the program's requirement, of
the answers at a stale offset and of a reversed history are in
`Fixtures/SecondCase.lean` and `Fixtures/PrefixInduction.lean`.
-/

namespace SecondCaseRuns.LoweredWalk.Controls
open Kernel OwnFixture SecondCaseBody StateProof PathInstances EntryReturnInstances

/-- The moments of the execution, each before the machine after it. -/
def momentsFrom : Nat → Moment → List Moment
  | 0, k => [k]
  | n + 1, k => k ::
    match nextMachines secondCaseLowered inputs k.current with
    | m :: _ => momentsFrom n (nextMoment k m)
    | [] => []

def moments : List Moment := momentsFrom 128 firstMoment

/-- The first moment at a node of the program. -/
def atNode (p : Pt) : Option Moment :=
  moments.find? fun k => (readyOf k.current).any fun x => decide (x.2.point = p)

def recordsAt (k : Moment) (m : M) : ArrivalState Pt :=
  arrivalsInto reading.joinOf reading.preds reading.opens k.records (stepArrivals k.current m) m

/-- The evidence at the machine `m` after the moment `k`, where `prev` gave
what a call returned. -/
def passes (k : Moment) (prev m : M) : Bool := (visitMoment prev m (recordsAt k m) k.trails true).ok

/-- The store with another value in one variable of an activation. -/
def withInt (s : Store) (act : ActId) (x : String) (z : Int) : Store :=
  { s with roots := s.roots.map fun e =>
      if decide (e.1 = Root.binding act x) then (e.1, .owned (.int 64 false z)) else e }

/-! ## A row that computes another value -/

/-- `fill` adds one too many at the node that computes the sum it stores. -/
def wrongSum : Lowered := { secondCaseLowered with patch := secondCasePatches wrapAddOne }

def afterRow (c : Lowered) : Option Bool := do
  let k ← atNode (1, 2)
  let m ← (nextMachines c inputs k.current).head?
  return passes k k.current m

#guard afterRow secondCaseLowered == some true
#guard afterRow wrongSum == some false

/-! ## A call that returned another value -/

/-- What `total` returns, and the evidence at its caller's next machine, where
the value returned is the one `z` in its place. -/
def afterReturn (z : Option Int) : Option (Option Owned × Bool) := do
  let k ← atNode (2, 8)
  let m ← (nextMachines secondCaseLowered inputs k.current).head?
  let (id, f) ← (readyOf k.current).head?
  let prev : M := match z with
    | some z => { k.current with store := withInt k.current.store f.act sumT z }
    | none => k.current
  return (resultAt prev id, passes k prev m)

#guard match afterReturn none with | some (some (.int 64 false 18), true) => true | _ => false
#guard match afterReturn (some 19) with | some (some (.int 64 false 19), false) => true | _ => false

/-! ## A valuation given another value -/

def otherValue (v : SValuation) : SValuation :=
  { v with base := fun n => (v.base n).map fun _ => .int 64 false 4999
           own := fun n => (v.own n).map fun _ => .owned (.int 64 false 4999) }

/-- The edge from the node that computes `fill`'s sum, with the values of the
versions it makes changed by `change`. -/
def edgeUnder (change : SValuation → SValuation) : Option Bool := do
  let k ← atNode (1, 2)
  let m ← (nextMachines secondCaseLowered inputs k.current).head?
  let (id, f) ← (readyOf m).head?
  let a ← reading.readAt (recordsAt k m) id f m
  let pt ← secondCasePointOf f.point
  let t ← k.trails.find? fun t => decide (t.act = f.act)
  let q ← (sourcePath t.wit.last (sourcePoint pt)).head?
  let w ← edgeWitness a t.act (resultAt k.current id) t.wit q
  return (edgesTo (change (witnessValuation secondCaseSource a t.act q w)) t.body t.act m none
    (route t.stand.point 8 (SPt.of q)) t.stand).isSome

#guard edgeUnder id == some true
#guard edgeUnder otherValue == some false

/-! ## An entry whose requirement does not hold -/

/-- The entry of `fill`, which requires `count <= 4_u64`, with `count` given. -/
def entryWith (z : Int) : Option Bool := do
  let k ← atNode (1, 0)
  let (_, f) ← (readyOf k.current).head?
  let .entry sig := SymCode.into secondCaseSym (entryOf "fill") | none
  return entryB sig (entryArrival (σ := T) f.act (withInt k.current.store f.act "count" z)
    (ValidityDigest.ofTrace k.current.trace))

#guard entryWith 4 == some true
#guard entryWith 5 == some false

end SecondCaseRuns.LoweredWalk.Controls
