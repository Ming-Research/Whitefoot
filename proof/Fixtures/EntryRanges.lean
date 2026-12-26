import Fixtures.ComparedCalls

/-!
# A range of a row that does not stand at the call

The row `reads(a[i..j]), writes(b[k])` of a callee that forms `a[i..j]` only
after it has tested the ends. EFF-5 asks a call for `k < i`, and for nothing of
`i <= j` or of `j` against the length. Both reference parameters are given one
window of three elements, and `k` is 0.

`Past` passes 1 and 5. Chapter 9's path does not stand, so `ArgumentsApart`
says nothing of the range, and the states observe the elements 1 and 2: the
hypothesis `chosen` of `comparedApart_of_apart` is false and the comparison
holds. `Reversed` passes 2 and 1. The range names no element.
-/

namespace EntryRanges

open Kernel Probe.Calls RelProbe StateProbe
open StateProof.ComparedCalls
open ComparedCalls (windows window held store frame machine pairsApart aroundHolds)

def reads : List RowRegion := [{ path := [], selection := .interval "i" "j" }]
def writes : List (String × RowRegion) := [("b", { path := [.index "k"] })]
def row : EffRow := [ent .reads "a" [.range "i" "j"], ent .writes "b" [.index "k"]]

abbrev setting : StateSetting := windows reads writes

def positions : List String := ["i", "j", "k"]

def sig : EntrySig setting :=
  { fn := "grow",
    params := [("a", T.ref window, true), ("b", T.ref window, true)] ++ positions.map fun x => (x, u64, false),
    ctx := { params := [("a", T.ref window), ("b", T.ref window)] ++ positions.map fun x => (x, u64) },
    contract := { params := ["a", "b"] ++ positions, result := "out", requires := [], ensures := [] } }

def callee : Boundary FTy Clause := bnd ([refP "a", refP "b"] ++ positions.map fun x => valP x) row

def site : CallSite :=
  { callee := "grow", args := [.ref [loc "w"], .ref [loc "w"]] ++ positions.map fun x => .byValue false none [] x }

def params (i j k : Int) : List (RootEntry setting.toRelSetting) :=
  [("a", T.ref window, Held.ref (pl "w")), ("b", T.ref window, .ref (pl "w")), ("i", u64, o i), ("j", u64, o j),
    ("k", u64, o k)].map fun (x, ty, h) => { name := x, root := rootOf x, held := h, ty }

/-- The caller has proved `k < i` and nothing else. -/
def answers : OverlapAt FTy :=
  { ComparedCalls.answers false with pr := fun q => q == .lt (symIx "k") (symIx "i") }

def realization (i j k : Nat) : Realization FTy Nat :=
  { ComparedCalls.realization false i j with
    states := fun _ _ => answers
    val := fun _ _ s => if s == symIx "i" then i else if s == symIx "j" then j else k }

def filled : Held := held 3 0 [some 7, some 8, some 9, none]

def range : CodePath := loc "w" [.range "i" "j"]

def entered (i j k : Int) : Bool := comparedApart setting sig (store filled) (params i j k)

/-- Whether an effect chooses each place the states compare. -/
def allChosen (i j k : Nat) : Bool :=
  (comparisonParts setting sig (store filled) (params i j k)).any
    (chosen (realization i j k) (machine filled) frame "main" 0 site callee)

/-- Whether chapter 9 accepts the call, and its judgment holds in the store. -/
def judged (i j k : Nat) : Bool :=
  (eff5Check answers callee site).isNone &&
    pairsApart false (realization i j k) (machine filled) site callee &&
    aroundHolds (realization i j k) (machine filled) site callee

/-! ## The ends in order and within the length -/

#guard judged 1 3 0
#guard (realization 1 3 0).standsAt (machine filled) frame "main" 0 range
#guard allChosen 1 3 0
#guard entered 1 3 0

/-! ## The upper end past the length -/

#guard judged 1 5 0
#guard !(realization 1 5 0).standsAt (machine filled) frame "main" 0 range
#guard !allChosen 1 5 0
#guard entered 1 5 0
-- A slot of the range that the window still has is not apart, and EFF-5 refuses it.
#guard !entered 1 5 2

/-! ## The ends in the other order

Chapter 9 accepts the call and its judgment holds in the store. The states have
no positions for the range, so they compare nothing and refuse. -/

#guard judged 2 1 0
#guard (comparisonParts setting sig (store filled) (params 2 1 0)).isNone
#guard !entered 2 1 0

end EntryRanges
