import Fixtures.Lowering

/-!
# The overlap judgment against the machine's places

A bounded exhaustive check of `OverlapSound` and `SameOrDisjointSound` in one
store, under every valuation of two captured symbols over 0 to 2 (below
`len`, at `len`, and past it), with the state proving exactly the queries
true in that store and valuation. The judgment is monotone in the proved
queries, so the true ones are the strongest state. Where the judgment says
disjoint, and the two places meet the premises `OverlapSound` takes of them
(`boundsHold`, `shapedAlong`), no machine place one selects overlaps one the
other selects; where it says equal or disjoint, each pair is equal or does
not overlap, as it is where `equalOrDisjoint` admits an exchange of the two;
where it says one place, they select the same places. How many
pairs of the first places it gives each verdict is fixed (`verdictCounts`):
the guards the judgment holds for places a resolution never forms, such as
a place with a referent step, change none of them.

The first places are those of a struct of two windows of enums: every place
of depth up to three over fields, index steps, range steps, the measure
`len`, the four named parts and payload steps, beside the places of a named
constant window and of a reference parameter whose entry target is that
constant, which a caller may pass [REF-1]. The others reach what those leave
out: a full ring whose `head` is 1, subscripted and partitioned as a ring and
as a `Slots`, whose slot maps differ; the descriptor word of the slots; and
a reference variable `r` that names the struct, through its referent step.
Covers anchored at three of the places are judged against every place by
`judgeLoc`: a cover selects every place under its anchor's places.
-/

namespace OwnFixture

open Kernel

/-- An enum value of variant `tag` with two fields. -/
def eVal (tag : Nat) : Owned := .agg false tag (Parts.ofList [some (u 0), some (u 1)])

/-- A window of three slots holding two enums. -/
def window2 : Owned := storage 2 3 0 [some (eVal 0), some (eVal 1), none]

/-- A full ring of three slots whose `head` is 1. -/
def ring3 : Owned := storage 3 3 1 [some (u 7), some (u 8), some (u 9)]

/-- The oracle's activation. -/
def oracleAct : ActId := ([], 0)

/-- The store: binding `a` holds a struct of two such windows, `g` the ring,
the constant `T` one such window, the reference parameter `p` was passed `T`
on entry, and the reference variable `r` names `a`. -/
def oracleStore : Store :=
  { roots := [(.binding oracleAct "a", .owned (strct [window2, window2])), (.constant "T", .owned window2),
      (.binding oracleAct (entryName "p"), .ref ⟨.constant "T", []⟩),
      (.binding oracleAct "g", .owned ring3), (.binding oracleAct "r", .ref (Place.binding oracleAct "a"))],
    acts := [oracleAct] }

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

/-- The places the first ones leave out: the ring's subscripts and parts read
as a ring's and as a `Slots`', its slots' descriptor word, and the struct
through the reference variable `r`. -/
def extraPlaces : List (RPlace T) :=
  (["Ring<u64>", "Slots<u64>"].flatMap fun t =>
    ([0, 1].map fun s => at_ "g" [.index t s]) ++ [at_ "g" [.part t .filled], at_ "g" [.part t .free]]) ++
  [at_ "g" [.measure Layout.slots], at_ "g" [.measure Layout.len], B "g",
   via "r", via "r" [.field 0], via "r" [.field 1, .index tW 0]]

/-- The anchors of the covers compared. -/
def coverAnchors : List (RPlace T) := [B "a", at_ "a" [.field 0], B "g"]

/-- The valuations of the two symbols. -/
def oracleVals : List Valuation :=
  [0, 1, 2].flatMap fun x => [0, 1, 2].map fun y => fun s => if s == 0 then x else if s == 1 then y else s.own

/-- The state at a valuation: exactly the queries true in the store. -/
def oraclePr (val : Valuation) (x : Query T) : Bool := x.holds cells val oracleStore oracleAct

/-- The machine places a place selects at a valuation. -/
def oracleSel (val : Valuation) (p : RPlace T) : List Place := selPlaces cells val oracleStore oracleAct p

/-- Whether the judgment of one pair agrees with the machine's places. -/
def pairSound (val : Valuation) (p : RPlace T) (ps : List Place) (q : RPlace T) (qs : List Place) : Bool :=
  let pr := oraclePr val
  let equalOrApart := ps.all fun a => qs.all fun b => a == b || !a.overlaps b
  (!equalOrDisjoint p q || equalOrApart) &&
  match judge cells pr p q with
  | .disjoint =>
    !(boundsHold cells val oracleStore oracleAct p && boundsHold cells val oracleStore oracleAct q &&
        shapedAlong cells val oracleStore oracleAct p &&
        shapedAlong cells val oracleStore oracleAct q) ||
      ps.all fun a => qs.all fun b => !a.overlaps b
  | .sameOrDisjoint => equalOrApart
  | .same => ps == qs
  | .overlap => true

/-- The pairs of `places`, under one valuation, the judgment gets wrong. -/
def unsoundPairs (places : List (RPlace T)) (val : Valuation) : List (RPlace T × RPlace T) :=
  let cs := places.map fun p => (p, oracleSel val p)
  cs.flatMap fun (p, ps) => (cs.filter fun (q, qs) => !pairSound val p ps q qs).map fun (q, _) => (p, q)

/-- The places, under one valuation, a cover anchored at one of
`coverAnchors` is judged disjoint from while one of them overlaps a place
under one of the anchor's places. -/
def unsoundCovers (places : List (RPlace T)) (val : Valuation) : List (RPlace T × RPlace T) :=
  coverAnchors.flatMap fun c =>
    (places.filter fun p =>
      (judgeLoc cells (oraclePr val) (.path p) (.cover c (0, "a") [] false) == .disjoint ||
        judgeLoc cells (oraclePr val) (.cover c (0, "a") [] false) (.path p) == .disjoint) &&
      (oracleSel val p).any fun a => (oracleSel val c).any a.overlaps).map fun p => (c, p)

/-- What the judgment says of every pair of the first places, under every
valuation: how many pairs it judges one place, disjoint, equal or disjoint,
and overlapping. -/
def verdictCounts : List Nat :=
  let vs := oracleVals.flatMap fun val =>
    oraclePlaces.flatMap fun p => oraclePlaces.map fun q => judge cells (oraclePr val) p q
  [PathVerdict.same, .disjoint, .sameOrDisjoint, .overlap].map fun v => vs.countP (· == v)

#guard oraclePlaces.length == 43
#guard equalOrDisjoint (at_ "a" [.field 0, .index tW 0]) (at_ "a" [.field 0, .index tW 1])
#guard !equalOrDisjoint (at_ "a" [.field 0]) (at_ "a" [.field 0, .index tW 1])
#guard !equalOrDisjoint (at_ "a" [.field 0]) (at_ "a" [.field 1])
-- [OP-11] Two entries of one map may be exchanged whichever keys or key sets
-- select them, though no positions separate them (`judge`).
#guard equalOrDisjoint (at_ "a" [.key 0]) (at_ "a" [.key 1])
#guard equalOrDisjoint (at_ "a" [.keys 0, .index "Entries" 0]) (at_ "a" [.keys 1, .index "Entries" 1])
#guard !equalOrDisjoint (at_ "a" [.key 0]) (at_ "a" [.keys 1, .index "Entries" 1])
#guard verdictCounts == [387, 12648, 72, 3534]
#guard oracleVals.all fun v => (unsoundPairs oraclePlaces v).isEmpty
#guard oracleVals.all fun v => (unsoundPairs (oraclePlaces ++ extraPlaces) v).isEmpty
#guard oracleVals.all fun v => (unsoundCovers (oraclePlaces ++ extraPlaces) v).isEmpty

end OwnFixture
