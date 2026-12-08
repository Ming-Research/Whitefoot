import Fixtures.Lowering

/-!
# The overlap judgment against the machine's places

A bounded exhaustive check of `OverlapSound` and `SameOrDisjointSound`: in one
store, a struct of two windows of enums, every pair of resolved places of
depth up to three over fields, index steps, range steps, the measure `len`,
the four named parts and payload steps, beside the places of a named constant
window and of a reference parameter whose target is that constant, which a
caller may pass [REF-1], under every valuation of two captured
symbols over 0 to 2 (below `len`, at `len`, and past it), with the state
proving exactly the queries true in that store and valuation. The judgment is
monotone in the proved queries, so the true ones are the strongest state.
Where the judgment says disjoint, no machine place one selects overlaps one
the other selects; where it says equal or disjoint, each pair is equal or does
not overlap; where it says one place, they select the same places. The check
leaves out the premises `OverlapSound` takes of the places (`boundedIn`,
`shapedAlong`): the windows' slot map is the identity, so an offset past
`len` selects no slot an offset below it selects, and the conclusion holds of
every pair.
-/

namespace OwnFixture

open Kernel

/-- An enum value of variant `tag` with two fields. -/
def eVal (tag : Nat) : Owned := .agg false tag (Parts.ofList [some (u 0), some (u 1)])

/-- A window of three slots holding two enums. -/
def window2 : Owned := storage 2 3 0 [some (eVal 0), some (eVal 1), none]

/-- The store: binding `a` holds a struct of two such windows, the constant
`T` holds one such window, and the reference parameter `p` names `T`. -/
def oracleStore : Store :=
  { roots := [(.binding ([], 0) "a", .owned (strct [window2, window2])), (.constant "T", .owned window2),
      (.binding ([], 0) "p", .ref ⟨.constant "T", []⟩)] }

/-- The window type. -/
def tW : T := "Slots<E>"

/-- The resolved places compared, rooted in `a`, in `T` and in `p`. -/
def oraclePlaces : List (RPlace T) :=
  let below := fun (f : Nat) =>
    [[StepR.field f]] ++
    ([0, 1].map fun s => [.field f, .index tW s]) ++
    [[.field f, .range tW 0 1], [.field f, .range tW 1 0], [.field f, .measure Layout.len]] ++
    ([WinPart.next, .last, .filled, .free].map fun w => [.field f, .part tW w]) ++
    ([0, 1].flatMap fun s => [(0, 0), (0, 1), (1, 0), (1, 1)].map fun (v, k) =>
      [.field f, .index tW s, .payload v k])
  (B "a") :: ((below 0 ++ below 1).map fun s => at_ "a" s) ++
    ([SRoot.constant "T", .refParam "p"].flatMap fun r =>
      [(⟨r, []⟩ : RPlace T), ⟨r, [.index tW 0]⟩, ⟨r, [.index tW 1]⟩])

/-- The valuations of the two symbols. -/
def oracleVals : List Valuation :=
  [0, 1, 2].flatMap fun x => [0, 1, 2].map fun y => fun s => if s == 0 then x else if s == 1 then y else s

/-- Whether the judgment of one pair agrees with the machine's places. -/
def pairSound (val : Valuation) (p : RPlace T) (ps : List Place) (q : RPlace T) (qs : List Place) : Bool :=
  let pr := fun (x : Query T) => x.holds cells val oracleStore ([], 0)
  match judge cells pr p q with
  | .disjoint => ps.all fun a => qs.all fun b => !a.overlaps b
  | .sameOrDisjoint => ps.all fun a => qs.all fun b => a == b || !a.overlaps b
  | .same => ps == qs
  | .overlap => true

/-- The pairs, under one valuation, the judgment gets wrong. -/
def unsoundPairs (val : Valuation) : List (RPlace T × RPlace T) :=
  let cs := oraclePlaces.map fun p => (p, selPlaces cells val oracleStore ([], 0) p)
  cs.flatMap fun (p, ps) => (cs.filter fun (q, qs) => !pairSound val p ps q qs).map fun (q, _) => (p, q)

#guard oraclePlaces.length == 43
#guard oracleVals.all fun v => (unsoundPairs v).isEmpty

end OwnFixture
