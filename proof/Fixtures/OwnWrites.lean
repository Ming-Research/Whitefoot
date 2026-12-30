import Whitefoot.RowActsStatements
import Fixtures.ComparedCalls
import Fixtures.RangesBelow

/-!
# What a function writes itself beside what another parameter shows [EFF-1, EFF-5]

`PlaceApart` of a write rests on the row at the machine that makes it
(`RowApartOn`), and not on the comparison of the arguments at the entry. The
first section has a function after which that comparison no longer speaks of
what a parameter shows. In the second the comparison's own question is false of
a place that does not stand. In the third a path does not reach its end. The
last has the type of the value written, without which the store is not typed.
-/

namespace OwnWrites

open Kernel Probe.Calls RelProbe StateProbe
open CallViews.OwnWriteBesideLookup (stillCompared)
open ComparedCalls (word slotOf windows window held answers)

/-! ## The states' view -/

/-- `ComparedCalls.windows` with the last element among a window's parts. -/
def rows (reads : List RowRegion) (writes : List (String × RowRegion)) : StateSetting :=
  { windows reads writes with
    rowSlots := fun _ a sel _ => if sel == .window "last" then
        ((word Layout.len a).bind fun n => slotOf a (n - 1)).map fun k => [k]
      else none }

instance (reads : List RowRegion) (writes : List (String × RowRegion)) : DecidableEq (rows reads writes).Ty :=
  inferInstanceAs (DecidableEq T)

section

variable (reads : List RowRegion) (writes : List (String × RowRegion)) (ta tb : T)

/-- A function of two references, to `ta` and `tb`, and two positions. -/
def sig : EntrySig (rows reads writes) :=
  { fn := "grow", params := [("a", T.ref ta, true), ("b", T.ref tb, true), ("i", u64, false), ("j", u64, false)],
    ctx := { params := [("a", T.ref ta), ("b", T.ref tb), ("i", u64), ("j", u64)] },
    contract := { params := ["a", "b", "i", "j"], result := "out", requires := [], ensures := [] } }

/-- The state the function is entered in. -/
def body : State (rows reads writes) := entryRoots _ (sig reads writes ta tb)

/-- `w` and `v` hold these, `a` refers to `w`, and `b` to `to`. -/
def store (w v : Held) (to : String) (i j : Int) : Store :=
  storeOf [("w", w), ("v", v), ("a", .ref (pl "w")), ("b", .ref (pl to)), (entryName "a", .ref (pl "w")),
    (entryName "b", .ref (pl to)), ("i", o i), ("j", o j)]

/-- The arrival with the store `now`, the function having been entered with `entry`. -/
def arrival (to : String) (entry now : Store) : ArrivalAt (rows reads writes) :=
  { store := now, entry := entry, history := ([] : List Root), took := fun _ => none,
    place := fun r => some (pl (if r == "a^" then "w" else if r == "b^" then to else r)) }

/-- What `stillCompared` says at the arrival `a` of a write at `q` through `b`, the
arguments having been compared at `a0`. -/
def still (a0 a : ArrivalAt (rows reads writes)) (q : Place) : Option Bool := do
  let st := body reads writes ta tb
  let parts ← comparisonParts _ (sig reads writes ta tb) a0.entry (entryFrame _ (sig reads writes ta tb) a0).roots
  let d ← st.formal? "a^"
  let ty ← (st.rootVer "a^").bind st.tyOf
  let h ← a.capture d
  return stillCompared st a parts "b" q d ty h

/-- Whether a write at `q` through `b` is one the row declares, and is apart from
what `a` shows. -/
def writes_ (a : ArrivalAt (rows reads writes)) (q : Place) : Bool × Bool :=
  (attributedWrite (body reads writes ta tb) a "b^" q true, placeApart (body reads writes ta tb) a "b^" q)

end

/-- The slot `k` of the window at `x`. -/
def slotOfWindow (x : String) (k : Nat) : Place := (pl x).below [Layout.slots, k]

/-- The row `reads(a[i]), writes(b[j])`, and the state it is entered in. -/
abbrev onRing : StateSetting := rows ComparedCalls.Ring.reads ComparedCalls.Ring.writes
def ringBody : State onRing := body ComparedCalls.Ring.reads ComparedCalls.Ring.writes window window

/-! ## The function's row in the store -/

/-- What a place selects where it meets its bounds and shapes (`RPlace.Stands`). -/
def stands (o : OverlapAt FTy) (val : Valuation) (st : Store) (p : RPlace FTy) : Option Sel :=
  if p.heldAt o.tc val st act0 then concretize o.tc val st act0 p else none

/-- The paths a function's callers compare, resolved. -/
def covers (self : Boundary FTy Clause) (o : OverlapAt FTy) : List (RPlace FTy) :=
  (comparedCovers self).filterMap fun (_, c) => match o.resolve c with
    | some (.path p) => some p
    | _ => none

/-- Whether the row holds two of its paths apart, and whether `RowApartOn` holds of
its paths in the store. -/
def rowSays (self : Boundary FTy Clause) (o : OverlapAt FTy) (val : Valuation) (st : Store) : Bool × Bool :=
  let pairs := (covers self o).flatMap fun p => (covers self o).filterMap fun q =>
    if rowApart self o p q || rowApart self o q p then some (p, q) else none
  (!pairs.isEmpty, pairs.all fun (p, q) => [p, p.duringCall].all fun p => [q, q.duringCall].all fun q =>
    (stands o val st q).all fun y => ((stands o val st p).all fun x => RangesBelow.apart x y) &&
      (List.range (p.steps.length + 1)).all fun k => (stands o val st (p.take k)).all fun z => !y.holds z.storage)

/-- The values of the positions `i` and `j`. -/
def val (i j : Nat) : Valuation := fun s => if s == symIx "i" then i else j

/-! ## An element taken before a write through the other parameter

The row is `writes(a.last), writes(a.len), writes(b[j])`, `a` and `b` being two
windows. After the function takes the last element of `a`, `a.last` is a slot that
the comparison at the entry did not have, so `stillCompared` is false. The write of
`b[j]` is apart from what `a` shows all the same. -/
namespace TakenFirst

def written : List (String × RowRegion) :=
  [("a", { path := [], selection := .window "last" }), ("a", { path := [], selection := .measure "len" }),
    ("b", { path := [.index "j"] })]

def other : Held := held 1 0 [some 8]
def entry : Store := store (held 2 0 [some 7, some 6]) other "v" 0 0
/-- The store after the last element of `a` is taken. -/
def taken : Store := store (held 1 0 [some 7, none]) other "v" 0 0

def at_ (now : Store) : ArrivalAt (rows [] written) := arrival [] written "v" entry now

#guard still [] written window window (at_ entry) (at_ entry) (slotOfWindow "v" 0) == some true
#guard still [] written window window (at_ entry) (at_ taken) (slotOfWindow "v" 0) == some false
#guard writes_ [] written window window (at_ entry) (slotOfWindow "v" 0) == (true, true)
#guard writes_ [] written window window (at_ taken) (slotOfWindow "v" 0) == (true, true)
-- The slot that `a.last` selects now is one `a` shows.
#guard writes_ [] written window window (at_ taken) (slotOfWindow "w" 0) == (false, false)

end TakenFirst

/-! ## An offset past a ring's length, inside the function

`ComparedCalls.Ring` in the function called: `reads(a[i]), writes(b[j])` on one ring
of two elements, with `i` 0 and `j` 2. The slot map gives both offsets one slot, so
that the two paths are apart, as the answers of chapter 9 say, is false of the
store. `RowApartOn` holds, since `b[2]` does not stand. A write at an offset within
the length is apart from the element read. -/
namespace InRing

open ComparedCalls (callee)
open ComparedCalls.Ring (filled)

def at_ (j : Int) : ArrivalAt onRing :=
  arrival _ _ "w" (store filled filled "w" 0 j) (store filled filled "w" 0 j)

def read : RPlace FTy := ⟨.refParam "a", [.index .u64 (symIx "i")]⟩
def written : RPlace FTy := ⟨.refParam "b", [.index .u64 (symIx "j")]⟩

#guard rowApart (callee ComparedCalls.Ring.row) (answers true) read written
#guard !(Query.apart read written).holds (answers true).tc (val 0 2) (store filled filled "w" 0 2) act0
#guard rowSays (callee ComparedCalls.Ring.row) (answers true) (val 0 2) (store filled filled "w" 0 2) == (true, true)
#guard rowSays (callee ComparedCalls.Ring.row) (answers true) (val 0 1) (store filled filled "w" 0 1) == (true, true)
-- One offset for both, which no caller may pass.
#guard rowSays (callee ComparedCalls.Ring.row) (answers true) (val 0 0) (store filled filled "w" 0 0) == (true, false)
#guard writes_ _ _ window window (at_ 1) (slotOfWindow "w" 1) == (true, true)
-- No slot is the one of the offset 2, and slot 0 is what `a[0]` shows.
#guard writes_ _ _ window window (at_ 2) (slotOfWindow "w" 0) == (false, false)

end InRing

/-! ## A path that does not reach its end

The row is `reads(a.Branch.c[j]), writes(b)`, and what `a` refers to is another variant,
so the path selects nothing there. A write of `b` is apart from the value where
the two parameters are, and `RowApartOn` is false where they refer to one place:
what `b` selects covers the value whose variant the path asks. -/
namespace NoPayload

def reads : List RowRegion := [{ path := [.payload "Branch" "c", .index "j"] }]
def written : List (String × RowRegion) := [("b", { path := [] })]
def row : EffRow := [ent .reads "a" [.payload "Some" "value", .index "j"], ent .writes "b" []]

/-- The store in which `b` refers to `to`. -/
def passed (to : String) : Store := store (.owned (jump 4)) (.owned (jump 5)) to 0 0
def at_ (to : String) : ArrivalAt (rows reads written) := arrival _ _ to (passed to) (passed to)

#guard (covers (ComparedCalls.callee row) (answers false)).map (fun p =>
  (stands (answers false) (val 0 0) (passed "v") p).isSome) == [false, true]
#guard writes_ reads written T.insn T.insn (at_ "v") (pl "v") == (true, true)
#guard rowSays (ComparedCalls.callee row) (answers false) (val 0 0) (passed "v") == (true, true)
#guard writes_ reads written T.insn T.insn (at_ "w") (pl "w") == (true, false)
#guard rowSays (ComparedCalls.callee row) (answers false) (val 0 0) (passed "w") == (true, false)

end NoPayload

/-! ## The type of the value written

The function writes `b[j]`. With a value of the element's type the store is typed
after the write, and with a `Bool` it is not. `Act.WritesTyped`, which `WritesTake`
asks of the act, holds of the first alone. -/
namespace WrittenType

/-- The entry state, in which `x` names an integer and `y` a `Bool`. -/
def st : State onRing :=
  ringBody.applyAll [.lit "x" (u 9) u64, .lit "y" (Owned.bool true) T.bool]

def act (x : String) : Act onRing := .through (entryVerName "b") [.index "j"] (.value x) "b1"

/-- The arrival whose element `b[1]` is `x`. -/
def after (x : Owned) : ArrivalAt onRing :=
  let ring := Owned.agg false 0 (Parts.ofList [some (u 2), some (u 2), some (u 0),
    some (.agg false 0 (Parts.ofList [some (u 7), some x]))])
  arrival _ _ "w" (store ComparedCalls.Ring.filled ComparedCalls.Ring.filled "w" 0 1)
    (store (.owned ring) ComparedCalls.Ring.filled "w" 0 1)

#guard storeTyped _ ringBody (after (u 9))
#guard !storeTyped _ ringBody (after (Owned.bool true))

/-- The type a place has is the type of the value written there, decided. -/
def sameTyped {α : Type} [DecidableEq α] (place value : Option α) : Bool := place.all fun t => decide (value = some t)

theorem sameTyped_iff {α : Type} [DecidableEq α] (place value : Option α) :
    sameTyped place value = true ↔ ∀ t, place = some t → value = some t := by
  unfold sameTyped
  cases place <;> simp

/-- The types of the place `act` writes and of the value it writes. -/
def types (x : String) : Bool :=
  sameTyped (((st.tyOf (st.canon (entryVerName "b"))).bind onRing.referent).bind
    (pathTy onRing · [.index "j"])) (st.tyOf (st.canon x))

#guard (((st.tyOf (st.canon (entryVerName "b"))).bind onRing.referent).bind
  (pathTy onRing · [.index "j"])).isSome

theorem typed : (act "x").WritesTyped st :=
  (sameTyped_iff _ _).mp (show types "x" = true by decide +kernel)

theorem refused : ¬ (act "y").WritesTyped st :=
  fun h => absurd ((sameTyped_iff _ _).mpr h) (show ¬ types "y" = true by decide +kernel)

/-- A consumption leaves no value to have a type. -/
theorem consumed (ver : String) : (Act.write "i" [] .consumed ver : Act onRing).WritesTyped st :=
  trivial

end WrittenType

/-! ## A saved slot and the parameter that declares the update

Both parameters select the same ring. Compare the saved slot, the
selected parameter’s authority and the path contributed by the node.
These are checks of the individual projections, with no assumption
that a complete execution accepts the wrong row. -/
namespace SavedSlot

def element : RowRegion := { path := [.index "j"] }
def lengthOnly : RowRegion := { path := [], selection := .measure "len" }

def update (owner : String) (region : RowRegion) (saved : Place) : Option (Bool × Bool × Bool) := do
  let ws := [(owner, region)]
  let st := body [] ws window window
  let ring := ComparedCalls.Ring.filled
  let s := store ring ring "w" 0 1
  let a := arrival [] ws "w" s s
  let some (.owned contents) := s.get? (pl "w") | none
  let v : SValuation := {
    base := fun x => some (if x == entryVerName "j" then u 1
      else if x == entryVerName "i" then u 0 else contents)
    own := fun _ => none
    place := a.place
    took := a.took
  }
  let ref := entryVerName "b"
  let path : SPath := [.index (entryVerName "j")]
  let [t] := (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll _ v st)) | none
  let dest ← throughPlace _ st v s ref t path
  guard (t.root == "b^")
  guard (region.measured || attributedWrite st a (referentName owner) dest true)
  let listed := st.writtenListed ref path [⟨.refParam owner, [.index "j"]⟩]
  return (dest == saved, attributedWrite st a t.root dest true, listed)

#guard update "b" element (slotOfWindow "w" 1) == some (true, true, true)
#guard update "b" element (slotOfWindow "w" 0) == some (false, true, true)
#guard update "a" element (slotOfWindow "w" 1) == some (true, false, false)
-- The path still names b, but a length-only row cannot authorize a slot.
#guard update "b" lengthOnly (slotOfWindow "w" 1) == some (true, false, true)

end SavedSlot

end OwnWrites
