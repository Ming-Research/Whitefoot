import Fixtures.ComparedCalls

/-!
# A range of a row that does not stand at the call

The row `reads(a[i..j]), writes(b[k])` of a callee that forms `a[i..j]` only
after it has tested the ends. EFF-5 asks a call for `k < i`, and for nothing of
`i <= j` or of `j` against the length. Both reference parameters are given one
window of three elements, and `k` is 0.

The second call passes 1 and 5. Chapter 9's path does not stand, and the
states observe the elements 1 and 2, the ones below the length.
`ArgumentsApart.below` speaks of these, with the range named by a path or by a
loop-header summary, and is false where `k` is 2. The last calls pass 2 and 1, and the range names no element.
-/

namespace EntryRanges

open Kernel Probe.Calls RelProbe StateProbe
open StateProof.ComparedCalls
open ComparedCalls (windows window held store frame machine pairsApart aroundHolds belowHolds positionsHold)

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

/-- The same call with each reference argument carried around a loop: its paths
are of one loop-header summary, whose current target is the window. -/
def summarized (i j k : Nat) : Realization FTy Nat :=
  { realization i j k with
    states := fun _ _ => { answers with
      resolve := fun p => (answers.resolve p).map fun l => .cover ⟨l.known.root, []⟩ (0, "h") l.known.steps false }
    targets := fun _ _ _ => some (.one (pl "w")) }

/-- What the step passes. -/
def passed (i j k : Int) : List (String × Held) :=
  [("a", .ref (pl "w")), ("b", .ref (pl "w")), ("i", o i), ("j", o j), ("k", o k)]

def filled : Held := held 3 0 [some 7, some 8, some 9, none]

def range : CodePath := loc "w" [.range "i" "j"]

def entered (i j k : Int) : Bool := comparedApart setting sig (store filled) (params i j k)

/-- Whether an effect chooses each place the states compare, by a realization
of the call. -/
def allChosen (r : Nat → Nat → Nat → Realization FTy Nat) (i j k : Nat) : Bool :=
  (comparisonParts setting sig (store filled) (params i j k)).any
    (chosen (r i j k) (machine filled) frame "main" 0 site callee)

/-- Whether chapter 9 accepts the call, and its judgment holds in the store. -/
def judged (r : Nat → Nat → Nat → Realization FTy Nat) (i j k : Nat) : Bool :=
  (eff5Check ((r i j k).states "main" 0) callee site).isNone &&
    pairsApart false (r i j k) (machine filled) site callee &&
    aroundHolds (r i j k) (machine filled) site callee &&
    belowHolds (r i j k) (machine filled) site callee

/-! ## The ends in order and within the length -/

#guard judged realization 1 3 0
#guard judged summarized 1 3 0
#guard (realization 1 3 0).standsAt (machine filled) frame "main" 0 range
#guard allChosen realization 1 3 0
#guard allChosen summarized 1 3 0
#guard entered 1 3 0

/-! ## The upper end past the length -/

#guard judged realization 1 5 0
#guard judged summarized 1 5 0
#guard !(realization 1 5 0).standsAt (machine filled) frame "main" 0 range
#guard !(summarized 1 5 0).standsAt (machine filled) frame "main" 0 range
#guard allChosen realization 1 5 0
#guard allChosen summarized 1 5 0

theorem holds : ArgumentsApart (realization 1 5 0) (machine filled) frame "main" 0 site callee (passed 1 5 0) :=
  ComparedCalls.argumentsApart_of (by decide +kernel)

theorem summary_holds : ArgumentsApart (summarized 1 5 0) (machine filled) frame "main" 0 site callee (passed 1 5 0) :=
  ComparedCalls.argumentsApart_of (by decide +kernel)

/-- The states' comparison at the entry, from chapter 9's judgment. -/
theorem compared : comparedApart setting sig (store filled) (params 1 5 0) = true :=
  comparedApart_of_apart holds (by decide +kernel)

/-! A slot of the range that the window still has is not apart from the write of
it. The states refuse it, and `below` alone of the judgment does: no caller that
proved `k < i` passes these values. -/

#guard !entered 1 5 2
#guard pairsApart false (realization 1 5 2) (machine filled) site callee
#guard aroundHolds (realization 1 5 2) (machine filled) site callee
#guard positionsHold (realization 1 5 2) (machine filled) site callee (passed 1 5 2)
#guard pairsApart false (summarized 1 5 2) (machine filled) site callee
#guard aroundHolds (summarized 1 5 2) (machine filled) site callee

theorem refused : ¬ ArgumentsApart (realization 1 5 2) (machine filled) frame "main" 0 site callee (passed 1 5 2) :=
  fun h => absurd (ComparedCalls.below_decided h) (by decide +kernel)

theorem summary_refused :
    ¬ ArgumentsApart (summarized 1 5 2) (machine filled) frame "main" 0 site callee (passed 1 5 2) :=
  fun h => absurd (ComparedCalls.below_decided h) (by decide +kernel)

-- A slot past the length is no element of the range.
#guard belowHolds (realization 1 5 3) (machine filled) site callee

/-! ## The ends in the other order

No offset is at or past the first end and below the second, so the states
observe the range's own part and no element. Nothing of `b` is compared with an
element, and any `k` is accepted. -/

#guard judged realization 2 1 0
#guard allChosen realization 2 1 0
#guard entered 2 1 0
#guard entered 2 1 2
/-- The parts of the row's range the states observe. -/
def rangeParts (i j k : Int) : List ObservedPart :=
  observePath setting (fun x => if x == "i" then some i else if x == "j" then some j else some k)
    (({ path := [], selection := .interval "i" "j" } : RowRegion).region fun _ => none) [] window
    (match filled with | .owned w => some w | _ => none) false

#guard (rangeParts 1 3 0).any (!·.support)
#guard (rangeParts 2 1 0).length == 1
#guard (rangeParts 2 1 0).all fun part => part.support && part.typed

-- Equal ends in a window with elements observe its support alone. A
-- nonempty range at the same offset observes an element as well.
#guard (rangeParts 0 0 0).length == 1
#guard (rangeParts 0 0 0).all fun part => part.support && part.typed
#guard (rangeParts 0 1 0).any (!·.support)

/-! ## An end that is no offset

The model keeps one comparison closed, the one of an end below zero, which no
value of an index type has. -/

#guard (comparisonParts setting sig (store filled) (params (-1) 1 0)).isNone
#guard (comparisonParts setting sig (store filled) (params 1 (-1) 0)).isNone

/-! ## Forming the range

A row's range may name no element where the callee has not formed it. The
formation itself asks that the ends are in order and within the length. -/

/-- Whether a callee forms `a[i..j]` with these ends. -/
def forms (i j : Int) : Bool :=
  (selectionAt { answers.tc with rangeKind := fun _ => some .contiguous } (store filled) (pl "w") .u64
    (fun x => if x == "i" then some (o i) else if x == "j" then some (o j) else none)
    (.interval .contiguous "i" "j" none)).isSome

#guard forms 1 3
#guard forms 2 2
#guard !forms 2 1
#guard !forms 1 5
#guard !forms (-1) 1

end EntryRanges
