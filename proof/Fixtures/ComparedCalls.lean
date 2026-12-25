import Whitefoot.StateProof.ComparedCalls
import Fixtures.CallReadings

/-!
# One window through two references, in the store

`StateProof/ComparedCalls.lean` over calls that pass one window for two
reference parameters. In the first the callee has a position through one of
them and writes a measure through the other: the states' comparison is proved
from chapter 9's judgment of the store. In the second an offset is past the
length of a ring, where the judgment would be false without its condition. In
the third a node's argument is a path the source does not pass.
-/

namespace ComparedCalls

open Kernel Probe.Calls RelProbe StateProbe
open StateProof.ComparedCalls

/-! ## Windows as the machine stores them -/

def word (i : Nat) (a : Owned) : Option Int :=
  match a.at? [i] with
  | some (.int _ _ z) => some z
  | _ => none

/-- The slot of an offset: `(head + i) mod cap` [WIN-1]. -/
def slotAt (a : Owned) (z : Int) : Option Nat := do
  let c ← word Layout.cap a
  let h ← word Layout.head a
  return ((h + z) % c).toNat

/-- The slot of an offset below the length. -/
def slotOf (a : Owned) (z : Int) : Option Nat := do
  let n ← word Layout.len a
  guard (0 ≤ z ∧ z < n)
  slotAt a z

/-- A setting whose windows are the machine's, with these rows. -/
def windows (reads : List RowRegion) (writes : List (String × RowRegion)) : StateSetting :=
  { StateCounter.IndexSupport.layout with
    toRelSetting := { StateCounter.IndexSupport.layout.toRelSetting with
      slotsPath := fun _ => [Layout.slots]
      slot := fun _ a z => slotOf a z }
    rowPaths := fun _ x => if x == "a" then reads else []
    rowWrites := fun _ => writes
    rowSlots := fun _ a sel _ => if sel == .window "next" then
        ((word Layout.len a).bind (slotAt a)).map fun k => [k]
      else none }

def window : T := T.arr u64

def sig (reads : List RowRegion) (writes : List (String × RowRegion)) : EntrySig (windows reads writes) :=
  { fn := "grow", params := [("a", T.ref window, true), ("b", T.ref window, true), ("i", u64, false), ("j", u64, false)],
    ctx := { params := [("a", T.ref window), ("b", T.ref window), ("i", u64), ("j", u64)] },
    contract := { params := ["a", "b", "i", "j"], result := "out", requires := [], ensures := [] } }

/-- A window of this length and head over its slots. -/
def held (len head : Int) (slots : List (Option Int)) : Held :=
  .owned (.agg false 0 (Parts.ofList [some (u len), some (u slots.length), some (u head),
    some (.agg false 0 (Parts.ofList (slots.map (·.map u))))]))

def store (w : Held) : Store := storeOf [("w", w), ("v", w)]

/-- The callee's parameters, both references at `w`. -/
def passed (i j : Int) : List (String × T × Held) :=
  [("a", T.ref window, .ref (pl "w")), ("b", T.ref window, .ref (pl "w")), ("i", u64, o i), ("j", u64, o j)]

def params (reads : List RowRegion) (writes : List (String × RowRegion)) (i j : Int) :
    List (RootEntry (windows reads writes).toRelSetting) :=
  (passed i j).map fun (x, ty, h) => { name := x, root := rootOf x, held := h, ty }

/-! ## Chapter 9's view of the call -/

/-- What OWN-7's judgment reads at the call: `i` is below the length of `w`
where `below`, and the positions `i` and `j` are distinct. -/
def answers (below : Bool) : OverlapAt FTy :=
  { overlapAt [("i", "j")] with
    tc := { callCells with subscript := fun _ => ⟨true, false, fun head cap i => (head + i) % cap⟩ }
    pr := fun q => match q with
      | .ltLen k base => below && k == symIx "i" && base == ⟨.binding "w", []⟩
      | .ne a b => a == symIx "i" && b == symIx "j"
      | _ => false
    resolve := fun p => some (.path ⟨p.root, p.steps.map fun s => match s with
      | .measure "len" => .measure Layout.len
      | s => stepOf s⟩) }

def realization (below : Bool) (i j : Nat) : Realization FTy Nat where
  site _ := some ("main", 0)
  entry _ := none
  states _ _ := answers below
  val _ _ s := if s == symIx "i" then i else j
  variantOf _ _ := none
  okTag := 0
  errTag := 1

def machine (w : Held) : Machine Nat := { store := store w }

def frame : Frame Nat := { point := 0, act := act0, origin := [] }

def site (x y : String) : CallSite :=
  { callee := "grow", args := [.ref [loc x], .ref [loc y], .byValue false none [] "i", .byValue false none [] "j"] }

def callee (row : EffRow) : Boundary FTy Clause := bnd [refP "a", refP "b", valP "i", valP "j"] row

/-- Whether the compared effects of a call are apart in the store: the pairs
`ArgumentsApart.apart` speaks of, or every pair where `every`. -/
def pairsApart (every : Bool) (r : Realization FTy Nat) (m : Machine Nat) (s : CallSite) (b : Boundary FTy Clause) :
    Bool :=
  (comparedPairs (callAccesses b s.args) (footprint b s.args) (keySetReads s)).all fun (x, y) =>
    !(x.access.write || y.access.write) ||
      (!every && !(r.standsAt m frame "main" 0 x.access.path && r.standsAt m frame "main" 0 y.access.path)) ||
      (r.placesAt m frame "main" 0 x.access.path).all fun p =>
        (r.placesAt m frame "main" 0 y.access.path).all fun q => !p.overlaps q

/-! ## A position through one, the length written through the other

The row is `reads(a[i]), writes(b.next), writes(b.len)`, and `i` is below the
length. -/
namespace Grow

def reads : List RowRegion := [{ path := [.index "i"] }]
def writes : List (String × RowRegion) :=
  [("b", { path := [], selection := .window "next" }), ("b", { path := [], selection := .measure "len" })]

def row : EffRow := [ent .reads "a" [.index "i"], ent .writes "b" [.part .next], ent .writes "b" [.measure "len"]]

/-- One element of three, at a head that is not the first slot. -/
def filled : Held := held 1 1 [none, some 7, none]

#guard (eff5Check (answers true) (callee row) (site "w" "w")).isNone
#guard pairsApart false (realization true 0 1) (machine filled) (site "w" "w") (callee row)
#guard !(callee row).lengthsRead

/-- The states' comparison at `grow`'s entry, from chapter 9's judgment of the
call in the store. The function is outside `LookupLengthsRead`. -/
theorem entered (h : ArgumentsApart (realization true 0 1) (machine filled) frame "main" 0 (site "w" "w")
    (callee row) ((passed 0 1).map fun (x, _, h) => (x, h))) :
    comparedApart (windows reads writes) (sig reads writes) (store filled) (params reads writes 0 1) = true :=
  comparedApart_of_apart h (by decide +kernel)

/-- With both positions one, a row that writes `b[j]` is not apart, in either
view. -/
def clash : EffRow := [ent .reads "a" [.index "i"], ent .writes "b" [.index "j"]]

#guard !pairsApart false (realization true 0 0) (machine filled) (site "w" "w") (callee clash)
#guard !comparedApart (windows reads [("b", { path := [.index "j"] })]) (sig reads [("b", { path := [.index "j"] })])
  (store filled) (params reads [("b", { path := [.index "j"] })] 0 0)

end Grow

/-! ## An offset past a ring's length

A ring of two slots, both filled, is passed for `a` and `b` of a callee with
the row `reads(a[i]), writes(b[j])`, `i` being 0 and `j` 2. The two are proved
distinct, so EFF-5 accepts; the slot map gives both one slot. `b[2]` does not
stand, and the condition says nothing of it. Of every pair it would be false.
The states' lookup of `b[2]` fails and shows no slot. -/
namespace Ring

def reads : List RowRegion := [{ path := [.index "i"] }]
def writes : List (String × RowRegion) := [("b", { path := [.index "j"] })]
def row : EffRow := [ent .reads "a" [.index "i"], ent .writes "b" [.index "j"]]
def filled : Held := held 2 0 [some 7, some 8]

#guard (eff5Check (answers true) (callee row) (site "w" "w")).isNone
#guard pairsApart false (realization true 0 2) (machine filled) (site "w" "w") (callee row)
#guard !pairsApart true (realization true 0 2) (machine filled) (site "w" "w") (callee row)

theorem entered (h : ArgumentsApart (realization true 0 2) (machine filled) frame "main" 0 (site "w" "w")
    (callee row) ((passed 0 2).map fun (x, _, h) => (x, h))) :
    comparedApart (windows reads writes) (sig reads writes) (store filled) (params reads writes 0 2) = true :=
  comparedApart_of_apart h (by decide +kernel)

end Ring

/-! ## An argument the source does not pass

The step passes `w` for both references. A node that names `v` for the second
reads the same boundary, so `CallReading` has nothing to refuse, and EFF-5's
judgment is of another call: it accepts the row that clashes. The realization
of the call's arguments is what refuses the node. -/
namespace OtherArgument

def places : CodePath → List Place := (realization true 0 0).placesAt (machine Grow.filled) frame "main" 0

def args : List (String × Held) := (passed 0 0).map fun (x, _, h) => (x, h)

/-- Whether each reference passed selects the places of the path the node
names for it. -/
def selected (s : CallSite) : Bool :=
  (s.args.zip args).all fun (a, x) => match a with
    | .ref paths => paths.any fun p => x.2.targets == some (places p)
    | _ => true

#guard selected (site "w" "w")
#guard !selected (site "w" "v")
#guard (eff5Check (answers true) (callee [ent .reads "a" [], ent .writes "b" []]) (site "w" "w")).isSome
#guard (eff5Check (answers true) (callee [ent .reads "a" [], ent .writes "b" []]) (site "w" "v")).isNone

theorem refused (prog : Prog FTy Clause) : ¬ RefArgsRealized prog places (site "w" "v") args := by
  intro h
  obtain ⟨⟨x, hx, at_⟩, _⟩ := h.2 1 [loc "v"] (.ref (pl "w")) rfl rfl
  cases List.mem_singleton.mp hx
  exact absurd at_ (by decide +kernel)

end OtherArgument

end ComparedCalls
