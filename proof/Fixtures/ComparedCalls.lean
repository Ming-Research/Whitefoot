import Whitefoot.CallProof.Answers
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.CallProof.KeyAnswers
import Whitefoot.StateProof.SuppliedComparison
import Whitefoot.DescribeProof.Returns.Compared
import Fixtures.CallReadings

/-!
# One window through two references, in the store

`StateProof/ComparedCalls.lean` over calls that pass one window for two
reference parameters. In the first the callee has a position through one of
them and writes a measure through the other: the states' comparison is proved
from chapter 9's judgment of the store. In the second an offset is past the
length of a ring, where the judgment would be false without its condition. In
the third a node's argument is a path the source does not pass. The judgment
of the store (`ArgumentsApart`) is decided for the first two, each of its
clauses, and a call apiece shows what `around` and `positions` refuse
(`Fixtures/EntryRanges.lean` shows it of `below`). One more is a call
by which a function passes its own parameters on.
-/

namespace ComparedCalls

open Kernel Probe.Calls RelProbe StateProbe
open StateProof.ComparedCalls

/-- No point here is of a member of a parallel group. -/
instance : PointReading Nat := {}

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
    listedLayout := fun _ => none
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

/-- What the step passes. -/
def args (i j : Int) : List (String × Held) := (passed i j).map fun (x, _, h) => (x, h)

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

section Decided

variable {α β : Type} [DecidableEq α] [TypeSys α] [ContractReads β]

/-- Whether the compared effects of a call are apart in the store: the pairs
`ArgumentsApart.apart` speaks of, or every pair where `every`. -/
def pairsApart (every : Bool) (r : Realization α Nat) (m : Machine Nat) (s : CallSite) (b : Boundary α β) :
    Bool :=
  (comparedPairs (callAccesses b s.args) (footprint b s.args) (keySetReads s)).all fun (x, y) =>
    !(x.access.write || y.access.write) ||
      (!every && !(r.standsAt m frame "main" 0 x.access.path && r.standsAt m frame "main" 0 y.access.path)) ||
      (r.placesAt m frame "main" 0 x.access.path).all fun p =>
        (r.placesAt m frame "main" 0 y.access.path).all fun q => !p.overlaps q

/-! ### The judgment of the store, decided -/

variable {r : Realization α Nat} {m : Machine Nat} {s : CallSite} {b : Boundary α β}
  {args : List (String × Held)}

/-- No place `y` writes covers the storage a part of `x`'s path ends at, where
both stand. -/
def clear (r : Realization α Nat) (m : Machine Nat) (x y : CallEffect) : Bool :=
  !y.access.write || !r.standsAt m frame "main" 0 y.access.path ||
    (List.range (x.access.path.steps.length + 1)).all fun n =>
      !r.standsAt m frame "main" 0 (x.access.path.upTo n) ||
        (r.selectedAt m frame "main" 0 (x.access.path.upTo n)).all fun z =>
          (r.placesAt m frame "main" 0 y.access.path).all fun q => !q.covers z.storage

/-- `ArgumentsApart.around`, decided. -/
def aroundHolds (r : Realization α Nat) (m : Machine Nat) (s : CallSite) (b : Boundary α β) : Bool :=
  (comparedPairs (callAccesses b s.args) (footprint b s.args) (keySetReads s)).all fun x =>
    clear r m x.1 x.2 && clear r m x.2 x.1

/-- What `x` has below the length, where its path ends in a range, is apart
from what `y` selects and covers no storage a part of `y`'s path ends at. -/
def belowApart (r : Realization α Nat) (m : Machine Nat) (x y : CallEffect) : Bool :=
  !(x.access.write || y.access.write) ||
    (r.belowAt m frame "main" 0 x.access.path).all fun X => X.places.all fun p =>
      (!r.standsAt m frame "main" 0 y.access.path || (r.selectedAt m frame "main" 0 y.access.path).all fun Y =>
        Y.places.all fun q => !p.overlaps q) &&
      ((r.belowAt m frame "main" 0 y.access.path).all fun Y => Y.places.all fun q => !p.overlaps q) &&
      (List.range (y.access.path.steps.length + 1)).all fun n =>
        !r.standsAt m frame "main" 0 (y.access.path.upTo n) ||
          (r.selectedAt m frame "main" 0 (y.access.path.upTo n)).all fun z => !p.covers z.storage

/-- `ArgumentsApart.below`, decided. -/
def belowHolds (r : Realization α Nat) (m : Machine Nat) (s : CallSite) (b : Boundary α β) : Bool :=
  (comparedPairs (callAccesses b s.args) (footprint b s.args) (keySetReads s)).all fun x =>
    belowApart r m x.1 x.2 && belowApart r m x.2 x.1

instance (val : Valuation) (v : String) (z : Int) (s : RStep) (t : StepR α) : Decidable (PositionIs val v z s t) := by
  unfold PositionIs
  split <;> infer_instance

/-- `ArgumentsApart.positions`, decided. -/
def positionsHold (r : Realization α Nat) (m : Machine Nat) (s : CallSite) (b : Boundary α β)
    (args : List (String × Held)) : Bool :=
  (List.range s.args.length).all fun k =>
    match (s.args[k]? : Option CallArg), ((args.map (·.2))[k]? : Option Held) with
    | some (.byValue _ _ _ v), some (.owned (.int _ _ z)) =>
      (callAccesses b s.args ++ footprint b s.args).all fun e =>
        (List.range (e.access.path.steps.length + 1)).all fun n =>
          match (e.access.path.upTo n).steps.getLast?, (r.states "main" 0).resolve (e.access.path.upTo n) with
          | some step, some l =>
            match l.last? with
            | some t => decide (PositionIs (r.val m frame) v z step t)
            | none => true
          | _, _ => true
    | _, _ => true

theorem upTo_min (p : CodePath) (n : Nat) : p.upTo n = p.upTo (min n p.steps.length) := by
  unfold CodePath.upTo
  rcases Nat.le_total n p.steps.length with le | le
  · rw [Nat.min_eq_left le]
  · rw [Nat.min_eq_right le, List.take_of_length_le le, List.take_length]

theorem min_mem (n k : Nat) : min n k ∈ List.range (k + 1) :=
  List.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right _ _))

/-- The four clauses, each decided, are the judgment. -/
theorem argumentsApart_of
    (h : (pairsApart false r m s b && aroundHolds r m s b && belowHolds r m s b && positionsHold r m s b args) = true) :
    ArgumentsApart r m frame "main" 0 s b args := by
  obtain ⟨h, positions⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, below⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨apart, around⟩ := Bool.and_eq_true_iff.mp h
  refine { apart := ?_, around := ?_, below := ?_, positions := ?_ }
  · intro x y hxy hw hx hy p hp q hq
    have at_ := List.all_eq_true.mp apart (x, y) hxy
    simp only [hw, hx, hy, Bool.not_true, Bool.not_false, Bool.true_and, Bool.and_self, Bool.false_or,
      List.all_eq_true, Bool.not_eq_true'] at at_
    exact at_ p hp q hq
  · intro x y hxy hw hy n z hn hz q hq
    have both : clear r m x y = true := by
      rcases hxy with h | h
      · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp around _ h)).1
      · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp around _ h)).2
    unfold clear at both
    simp only [hw, hy, Bool.not_true, Bool.false_or] at both
    rw [upTo_min] at hn hz
    have at_ := List.all_eq_true.mp both _ (min_mem n _)
    simp only [hn, hz, Option.all_some, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.not_eq_true'] at at_
    exact at_ q hq
  · intro x y hxy hw X hX p hp
    have both : belowApart r m x y = true := by
      rcases hxy with h | h
      · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp below _ h)).1
      · exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp below _ h)).2
    unfold belowApart at both
    simp only [hw, hX, Bool.not_true, Bool.false_or, Option.all_some] at both
    have at_ := List.all_eq_true.mp both p hp
    obtain ⟨at_, parts⟩ := Bool.and_eq_true_iff.mp at_
    obtain ⟨whole, ranges⟩ := Bool.and_eq_true_iff.mp at_
    refine ⟨fun Y hY q hq => ?_, fun n z hn hz => ?_⟩
    · rcases hY with ⟨hy, hY⟩ | hY
      · simp only [hy, hY, Bool.not_true, Bool.false_or, Option.all_some] at whole
        simpa only [Bool.not_eq_true'] using List.all_eq_true.mp whole q hq
      · simp only [hY, Option.all_some] at ranges
        simpa only [Bool.not_eq_true'] using List.all_eq_true.mp ranges q hq
    · rw [upTo_min] at hn hz
      have at_ := List.all_eq_true.mp parts _ (min_mem n _)
      simpa only [hn, hz, Bool.not_true, Bool.false_or, Option.all_some, Bool.not_eq_true'] using at_
  · intro k move place offsets v bits signed z ha hv e he n step l t hs hl ht
    have at_ := List.all_eq_true.mp positions k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp ha).1)
    simp only [ha, hv] at at_
    rw [upTo_min] at hs hl
    have at_ := List.all_eq_true.mp (List.all_eq_true.mp at_ e he) _ (min_mem n _)
    simp only [hs, hl, ht] at at_
    exact of_decide_eq_true at_

omit [TypeSys α] in
theorem clear_of {x y : CallEffect} (h : y.access.write = true → r.standsAt m frame "main" 0 y.access.path = true →
    ∀ n z, r.standsAt m frame "main" 0 (x.access.path.upTo n) = true →
      r.selectedAt m frame "main" 0 (x.access.path.upTo n) = some z → ∀ q ∈ r.placesAt m frame "main" 0 y.access.path,
        q.covers z.storage = false) : clear r m x y = true := by
  unfold clear
  cases hw : y.access.write with
  | false => rfl
  | true =>
    cases hy : r.standsAt m frame "main" 0 y.access.path with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      refine List.all_eq_true.mpr fun n _ => ?_
      cases hn : r.standsAt m frame "main" 0 (x.access.path.upTo n) with
      | false => rfl
      | true =>
        simp only [Bool.not_true, Bool.false_or]
        cases hz : r.selectedAt m frame "main" 0 (x.access.path.upTo n) with
        | none => rfl
        | some z =>
          simp only [Option.all_some, List.all_eq_true, Bool.not_eq_true']
          exact h hw hy n z hn hz

/-- So a call of which the second is false is refused by `around`. -/
theorem around_decided (h : ArgumentsApart r m frame "main" 0 s b args) : aroundHolds r m s b = true :=
  List.all_eq_true.mpr fun x hx => Bool.and_eq_true_iff.mpr
    ⟨clear_of (h.around x.1 x.2 (.inl hx)), clear_of (h.around x.2 x.1 (.inr hx))⟩

omit [TypeSys α] in
theorem belowApart_of {x y : CallEffect} (h : (x.access.write || y.access.write) = true →
    ∀ X, r.belowAt m frame "main" 0 x.access.path = some X → ∀ p ∈ X.places,
      (∀ Y, ((r.standsAt m frame "main" 0 y.access.path = true ∧ r.selectedAt m frame "main" 0 y.access.path = some Y) ∨
        r.belowAt m frame "main" 0 y.access.path = some Y) → ∀ q ∈ Y.places, p.overlaps q = false) ∧
      ∀ n z, r.standsAt m frame "main" 0 (y.access.path.upTo n) = true →
        r.selectedAt m frame "main" 0 (y.access.path.upTo n) = some z → p.covers z.storage = false) :
    belowApart r m x y = true := by
  unfold belowApart
  cases hw : (x.access.write || y.access.write) with
  | false => rfl
  | true =>
    cases hX : r.belowAt m frame "main" 0 x.access.path with
    | none => rfl
    | some X =>
      simp only [Bool.not_true, Bool.false_or, Option.all_some]
      refine List.all_eq_true.mpr fun p hp => ?_
      obtain ⟨others, parts⟩ := h hw X hX p hp
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, List.all_eq_true.mpr fun n _ => ?_⟩
      · cases hy : r.standsAt m frame "main" 0 y.access.path with
        | false => rfl
        | true =>
          cases hY : r.selectedAt m frame "main" 0 y.access.path with
          | none => rfl
          | some Y =>
            simp only [Bool.not_true, Bool.false_or, Option.all_some, List.all_eq_true, Bool.not_eq_true']
            exact others Y (.inl ⟨hy, hY⟩)
      · cases hY : r.belowAt m frame "main" 0 y.access.path with
        | none => rfl
        | some Y =>
          simp only [Option.all_some, List.all_eq_true, Bool.not_eq_true']
          exact others Y (.inr hY)
      · cases hn : r.standsAt m frame "main" 0 (y.access.path.upTo n) with
        | false => rfl
        | true =>
          cases hz : r.selectedAt m frame "main" 0 (y.access.path.upTo n) with
          | none => rfl
          | some z =>
            simp only [Bool.not_true, Bool.false_or, Option.all_some, Bool.not_eq_true']
            exact parts n z hn hz

/-- One of which the third is false is refused by `below`. -/
theorem below_decided (h : ArgumentsApart r m frame "main" 0 s b args) : belowHolds r m s b = true :=
  List.all_eq_true.mpr fun x hx => Bool.and_eq_true_iff.mpr
    ⟨belowApart_of (h.below x.1 x.2 (.inl hx)), belowApart_of (h.below x.2 x.1 (.inr hx))⟩

/-- And one of which the fourth is false by `positions`. -/
theorem positions_decided (h : ArgumentsApart r m frame "main" 0 s b args) : positionsHold r m s b args = true := by
  refine List.all_eq_true.mpr fun k _ => ?_
  split
  · rename_i ha hv
    refine List.all_eq_true.mpr fun e he => List.all_eq_true.mpr fun n _ => ?_
    split
    · rename_i hs hl
      split
      · rename_i ht
        exact decide_eq_true (h.positions _ _ _ _ _ _ _ _ ha hv e he n _ _ _ hs hl ht)
      · rfl
    · rfl
  · rfl

end Decided

/-! ### The two views of the callee

Chapter 9's boundary of each callee below and the signature the states compare
by name the same parameters, entries, regions and contract reads. A program's have it
from `CallReading`, by `stateCallsAgree`. -/

/-- The setting's type of each of the boundary's. -/
def typeOf : FTy → T
  | .record => window
  | _ => u64

instance (reads : List RowRegion) (writes : List (String × RowRegion)) : DecidableEq (windows reads writes).Ty :=
  inferInstanceAs (DecidableEq T)

/-- Of a row whose one read is `a[i]`. -/
theorem reads_agree {reads : List RowRegion} {writes : List (String × RowRegion)} {row : EffRow}
    (states : ((windows reads writes).rowPaths "grow" "a").map RowRegion.rowTokens = [some ["[", "i", "]"]])
    (chapter9 : (callee row).rowEntries .reads = [("a", ["[", "i", "]"])]) (x : String) :
    ((windows reads writes).rowPaths "grow" x).map RowRegion.rowTokens =
      (((callee row).rowEntries .reads).filter (·.1 == x)).map fun e => some e.2 := by
  rw [chapter9]
  by_cases h : x = "a"
  · subst h
    rw [states]
    simp
  · have none_ : (windows reads writes).rowPaths "grow" x = [] := by
      show (if (x == "a") = true then reads else []) = []
      rw [beq_eq_false_iff_ne.mpr h]
      rfl
    have apart : ("a" == x) = false := beq_eq_false_iff_ne.mpr fun e => h e.symm
    rw [none_]
    simp [apart]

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

-- Remove the indexed read from the call below. The only comparison
-- parts covering the old element are traversal prefixes. They are
-- needed for separation but cannot authorize the read [WIN-2].
private def nextOnly : Option (Bool × Bool × Bool) := do
  let parts ← comparisonParts (windows [] writes) (sig [] writes) (store filled) (params [] writes 0 1)
  let covers := fun (k : Nat) => parts.filter fun p =>
    p.place.covers ((pl "w").below (Layout.slotPath k))
  return (!(covers 1).isEmpty, (covers 1).all (·.support), (covers 2).any (·.writes))

#guard nextOnly == some (true, true, true)

private def nextAccess (write : Bool) (path : Path) : Option Bool := do
  let parts ← comparisonParts (windows [] writes) (sig [] writes) (store filled) (params [] writes 0 1)
  return parts.any fun p => p.permitsAccess write ((pl "w").below path)

#guard nextAccess false (Layout.slotPath 1) == some false
#guard nextAccess false [] == some false
#guard nextAccess true (Layout.slotPath 2) == some true
#guard nextAccess true [Layout.len] == some true
-- `writes(b.next)` names the slot past the last element. A write of another
-- slot, of another word or of the whole window is outside the declared part.
#guard nextAccess true (Layout.slotPath 0) == some false
#guard nextAccess true (Layout.slotPath 1) == some false
#guard nextAccess true [Layout.head] == some false
#guard nextAccess true [Layout.cap] == some false
#guard nextAccess true [] == some false

-- The final selection is whole. The index itself needs the ring words.
private def indexedAccess (ring write : Bool) (word : Nat) : Option Bool := do
  let setting := { windows reads [] with
    layoutSupport := fun _ _ q => match q with
      | .slot _ => if ring then [[Layout.head], [Layout.cap], [Layout.bounds]] else []
      | _ => [] }
  let original := sig reads []
  let entry : EntrySig setting := {
    fn := original.fn, params := original.params
    contract := original.contract, ctx := original.ctx }
  let parts ← comparisonParts setting entry (store filled) (params reads [] 0 1)
  return parts.any fun p => p.permitsAccess write ((pl "w").below [word])

#guard indexedAccess true false Layout.head == some true
#guard indexedAccess true false Layout.cap == some true
#guard indexedAccess true true Layout.head == some false
#guard indexedAccess true false Layout.bounds == some false
#guard indexedAccess false false Layout.head == some false
#guard !({ argument := "b", place := pl "w", writes := false, contractRead := true } :
  ComparedPart).permitsAccess false (pl "w")

#guard (eff5Check (answers true) (callee row) (site "w" "w")).isNone
#guard pairsApart false (realization true 0 1) (machine filled) (site "w" "w") (callee row)

/-- The two views name the same of `grow`. -/
theorem views : CallViewsAgree "grow" (sig reads writes) typeOf (callee row) where
  params := by decide +kernel
  modes := by decide +kernel
  types := by decide +kernel
  reads := reads_agree (by decide +kernel) (by decide +kernel)
  writes := by decide +kernel
  regions := by decide +kernel
  contract := by decide +kernel

/-- Chapter 9's judgment of the call holds in the store. -/
theorem judged : ArgumentsApart (realization true 0 1) (machine filled) frame "main" 0 (site "w" "w") (callee row)
    (args 0 1) :=
  argumentsApart_of (by decide +kernel)

/-- The states' comparison at `grow`'s entry, from it. The row does not
name the length the lookup reads. -/
theorem entered :
    comparedApart (windows reads writes) (sig reads writes) (store filled) (params reads writes 0 1) = true :=
  comparedApart_of_apart judged (by decide +kernel)

/-- Changing only the state's read to the length leaves the caller's
comparison and even the full write list unchanged. Both arguments name
the same window, so this read conflicts with the write of its length. -/
def lengthRead : List RowRegion := [{ path := [], selection := .measure "len" }]

theorem missing_read_correspondence :
    ArgumentsApart (realization true 0 1) (machine filled) frame "main" 0 (site "w" "w") (callee row) (args 0 1) ∧
    (windows lengthRead writes).rowWrites "grow" = (windows reads writes).rowWrites "grow" ∧
    ¬ CallViewsAgree "grow" (sig lengthRead writes) typeOf (callee row) ∧
    (comparisonParts (windows lengthRead writes) (sig lengthRead writes) (store filled)
      (params lengthRead writes 0 1)).isSome = true ∧
    comparedApart (windows lengthRead writes) (sig lengthRead writes) (store filled)
      (params lengthRead writes 0 1) = false := by
  refine ⟨judged, rfl, ?_, by decide +kernel, by decide +kernel⟩
  intro agree
  have same := agree.reads "a"
  exact absurd same (by decide +kernel)

/-- With both positions one, a row that writes `b[j]` is not apart, in either
view. -/
def clash : EffRow := [ent .reads "a" [.index "i"], ent .writes "b" [.index "j"]]

#guard !pairsApart false (realization true 0 0) (machine filled) (site "w" "w") (callee clash)
#guard !comparedApart (windows reads [("b", { path := [.index "j"] })]) (sig reads [("b", { path := [.index "j"] })])
  (store filled) (params reads [("b", { path := [.index "j"] })] 0 0)

/-! ### The same read change with a window's cells and slot selection

The original probe tests the comparison only. Its setting lacks cells
and gives a full window an append slot. Keep that probe independent of
the evidence for the selection at every typed value. -/
namespace CheckedWindow

def full : Owned := .agg false 0 (Parts.ofList [some (u 1), some (u 1), some (u 0),
  some (.agg false 0 (Parts.ofList [some (u 7)]))])

#guard (windows reads writes).rangeCells.isNone
#guard (windows reads writes).rowSlots window full (.window "next") (fun _ => none) == some [0]

def around : Subscript := ⟨true, true, fun h c i => (h + i) % c⟩

def cells : TypeCells T :=
  { StateCounter.arrayCells with window := fun t => decide (t = window), subscript := fun _ => around }

def descriptorWord (w : Owned) (i : Nat) : Bool :=
  (wordIn w i).any fun (n : Nat) => decide (w.at? [i] = some (u (n : Int)))

def fitsWindow (w : Owned) : Bool :=
  windowShapedExcept cells window w (fun _ => false) && descriptorWord w Layout.len &&
    descriptorWord w Layout.head && descriptorWord w Layout.cap

def slots (w : Owned) (sel : SRowSelection) : Option (List Nat) := do
  let .window p := sel | none
  let part ← windowPart? p
  let n ← wordIn w Layout.len
  let h ← wordIn w Layout.head
  let c ← wordIn w Layout.cap
  return (partOffsets part n c).map (around.slot h c)

def setting (rs : List RowRegion) : StateSetting :=
  { windows rs writes with
    listedLayout := fun _ => none
    toRelSetting := { (windows rs writes).toRelSetting with
      slot := fun _ w z => do
        let n ← wordIn w Layout.len
        guard (0 ≤ z ∧ z.toNat < n)
        let h ← wordIn w Layout.head
        let c ← wordIn w Layout.cap
        return around.slot h c z.toNat }
    rangeCells := some cells
    typed := fun w (t : T) => if t = window then fitsWindow w else tTyped w t
    rowSlots := fun _ w s _ => slots w s }

theorem next_slots (rs : List RowRegion) (idx : String → Option Int) :
    SlotsGiven (setting rs) cells window (.window "next") idx fun _ n c => partOffsets .next n c := by
  intro w hw
  change (if window = window then fitsWindow w else tTyped w window) = true at hw
  rw [ite_eq_left rfl] at hw
  simp only [fitsWindow, descriptorWord, Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨_, n, hn, en⟩, h, hh, eh⟩, c, hc, ec⟩ := hw
  refine ⟨n, h, c, en, eh, ec, ?_⟩
  change slots w (.window "next") = some ((partOffsets .next n c).map (around.slot h c))
  simp only [slots, windowPart?, hn, hh, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem selects (rs : List RowRegion) : SRowSelection.SelectsAt (setting rs) window (.window "next") :=
  ⟨cells, .next, rfl, rfl, rfl, rfl, rfl, next_slots rs⟩

#guard fitsWindow full && slots full (.window "next") == some []
#guard match filled with
  | .owned w => fitsWindow w && slots w (.window "next") == some [2]
  | _ => false

def atCall : OverlapAt FTy :=
  { answers true with
    tc := { callCells with
      primitive := fun t => decide (t = .u64)
      elem := fun t => if t = .record then some .u64 else none
      window := fun t => decide (t = .record)
      subscript := fun _ => around }
    resolve := fun p => some (.path ⟨p.root, p.steps.map fun s => match s with
      | .index i => .index .record (symIx i)
      | .part p => .part .record p
      | .measure "len" => .measure Layout.len
      | s => stepOf s⟩) }

def caller : Realization FTy Nat := { realization true 0 1 with states := fun _ _ => atCall }

def signature (rs : List RowRegion) : EntrySig (setting rs) :=
  { fn := "grow", params := (sig rs writes).params, contract := (sig rs writes).contract,
    ctx := { params := (sig rs writes).ctx.params } }

def roots (rs : List RowRegion) : List (RootEntry (setting rs).toRelSetting) :=
  (passed 0 1).map fun (x, ty, h) => { name := x, root := rootOf x, held := h, ty }

theorem apart : ArgumentsApart caller (machine filled) frame "main" 0 (site "w" "w") (callee row) (args 0 1) :=
  argumentsApart_of (by decide +kernel)

theorem sameDeclaration : CallViewsAgree "grow" (signature reads) typeOf (callee row) where
  params := views.params
  modes := views.modes
  types := views.types
  reads := views.reads
  writes := views.writes
  regions := by decide +kernel
  contract := by decide +kernel

theorem original : comparedApart (setting reads) (signature reads) (store filled) (roots reads) = true :=
  comparedApart_of_apart apart (by decide +kernel)

def arrival : ArrivalAt (setting reads) :=
  let s := storeOf ([("unrelated", o 8), ("w", filled)] ++
    (args 0 1).map fun (x, h) => ("new." ++ x, h))
  { store := s, entry := s, history := ([] : List Root), took := fun _ => none,
    place := fun x => some (pl ("new." ++ x)) }

open StateProof DescribeProof.Returns in
theorem installed_comparison :
    comparisonParts (setting reads) (signature reads) (store filled) (roots reads) =
      comparisonParts (setting reads) (signature reads) arrival.entry
        (entryFrame (setting reads) (signature reads) arrival).roots := by
  apply comparison_installed
  · rfl
  · rfl
  · intro e he
    simp only [roots, passed, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl, rfl⟩
  · intro e he q hq
    simp only [roots, passed, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp only [o, heldPlaces, List.mem_singleton, List.not_mem_nil] at hq
    all_goals subst q; rfl
  · intros; rfl

open StateProof in
theorem changed_capture :
    ¬ FramesAlike.HeldAgree (store filled) (store (held 1 1 [none, some 8, none])) (.ref (pl "w")) := by
  intro h
  exact absurd (h (pl "w") (by simp [heldPlaces])) (by decide +kernel)

theorem changed :
    ¬ CallViewsAgree "grow" (signature lengthRead) typeOf (callee row) ∧
    (comparisonParts (setting lengthRead) (signature lengthRead) (store filled) (roots lengthRead)).isSome = true ∧
    comparedApart (setting lengthRead) (signature lengthRead) (store filled) (roots lengthRead) = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  intro agree
  exact absurd (agree.reads "a") (by decide +kernel)

open RegionReads

theorem beside (rs : List RowRegion) : WordsBesideSlots (setting rs) window := by
  intro a q wd mem
  cases q with
  | measure m =>
    change wd ∈ (if m == "len" then some [0] else (none : Option Path)).toList ++ [] at mem
    split at mem
    · rename_i hm
      have eq : wd = [0] := List.mem_singleton.mp mem
      subst wd
      exact ⟨0, [], rfl, by decide, fun _ => .inr (.inr ⟨m, rfl, ite_eq_left hm⟩)⟩
    · cases mem
  | slot z | segment z =>
    obtain rfl : wd = [0] := List.mem_singleton.mp mem
    exact ⟨0, [], rfl, by decide, fun _ => .inl rfl⟩
  | rowSlots sel =>
    obtain rfl : wd = [0] := List.mem_singleton.mp mem
    exact ⟨0, [], rfl, by decide, fun _ => .inr (.inl ⟨sel, rfl⟩)⟩

theorem alike (rs : List RowRegion) :
    SlotsAlike (setting rs) atCall.tc (Shaped atCall.tc) .record window u64 where
  element := rfl
  sequence := rfl
  layout := beside rs
  words := by
    intro a shape
    unfold Shaped at shape
    obtain ⟨_, _, _, _, n, _, _, c, _, _, h, _, _, _, _, rfl⟩ := window_form shape
    exact ⟨n.toNat, h.toNat, c.toNat, rfl, rfl, rfl, fun _ => (window_iff.mp shape).1.2.1⟩
  slot := by
    intro _ a n h c _ hn hh hc z k hit
    simp only [setting, hn, hh, hc, Option.bind_eq_bind, Option.bind_some, guard, Option.pure_def] at hit
    split at hit
    · rename_i hz
      exact ⟨z.toNat, (Int.toNat_of_nonneg hz.1).symm, hz.2, (Option.some.inj hit).symm⟩
    · cases hit
  found := by
    intro _ a n h c _ hn hh hc j hj
    simp [setting, hn, hh, hc, guard, hj]
  page := by
    intro _ a n h c _ _ _ _ x idx z ks _ impossible
    cases impossible
  window := by
    intro _ a n h c _ hn hh hc w idx ks hit
    change slots a (.window (partWord w)) = some ks at hit
    have part : windowPart? (partWord w) = some w := by cases w <;> rfl
    simp only [slots, part, hn, hh, hc, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hit
    exact (Option.some.inj hit).symm
  segment := by intro h; cases h

def aReads := formalReads (setting reads) (signature reads) "a"
def bReads := formalReads (setting reads) (signature reads) "b"

theorem indexListed :
    EntryListed (setting reads) atCall.tc (callee row) atCall aReads window FTy.record where
  rows := by
    intro eval val positions r mem
    obtain rfl : r = { path := [.index "i"] } := List.mem_singleton.mp mem
    have pos := positions false ⟨.refParam "a", [.index "i"]⟩
      ⟨.refParam "a", [.index FTy.record (symIx "i")]⟩ List.mem_cons_self rfl
      0 (.index "i") (.index FTy.record (symIx "i")) "i" (symIx "i") rfl rfl
      (.index "i" FTy.record (symIx "i")) (.name "i") List.mem_cons_self rfl
    refine ⟨ent .reads "a" [.index "i"], List.mem_cons_self, rfl, (fun h => nomatch h),
      rfl, [.index FTy.record (symIx "i")], rfl, ?_, fun h => nomatch h⟩
    have eq := pos.2.2 "i" rfl
    change Seen (setting reads) atCall.tc (Shaped atCall.tc) (fun x => eval (.name x)) val window
      [((eval (.name "i")).map ObservationStep.index).getD .missing]
      [.index FTy.record (symIx "i")] ∧ _
    rw [eq]
    exact ⟨.index rfl (fun _ e => Int.ofNat_inj.mp e) (alike reads) (.cut _ _),
      .index rfl (u := .u64) rfl rfl (.nil _)⟩
  contracts := by intro _ _ _ _ h; cases h
  selects := by
    intro r mem
    obtain rfl : r = { path := [.index "i"] } := List.mem_singleton.mp mem
    exact ⟨⟨fun _ _ tc h => by cases h; rfl, fun _ _ => trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩
  ranges := by intro h; cases h

theorem writesListed :
    EntryListed (setting reads) atCall.tc (callee row) atCall bReads window FTy.record where
  rows := by
    intro eval val _ r mem
    change r ∈ [({ path := [], selection := .window "next" } : RowRegion),
      { path := [], selection := .measure "len" }] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · have goes : Goes (setting reads) atCall.tc bReads (fun x => eval (.name x)) val window FTy.record
          [.group (.window "next")] [.part FTy.record .next] :=
        ⟨.window (w := .next) rfl (alike reads).toWindowAlike, .many (u := .u64) rfl rfl rfl rfl⟩
      refine ⟨ent .writes "b" [.part .next], by decide +kernel, rfl, fun _ => rfl, rfl,
        [.part FTy.record .next], rfl, goes, fun _ => ⟨goes, fun _ => ?_, fun h => nomatch h⟩⟩
      change Whole val [.group (.window "next")] [.part FTy.record .next]
      refine ⟨rfl, by simp, by simp, ?_⟩
      intro i z b s h
      cases i <;> simp at h
    · cases List.mem_singleton.mp mem
      have goes : Goes (setting reads) atCall.tc bReads (fun x => eval (.name x)) val window FTy.record
          [.measure "len"] [.measure Layout.len] :=
        ⟨.measure (fun _ _ h => (Option.some.inj h).symm) (beside reads), .measure (u := .u64) _ rfl rfl⟩
      exact ⟨ent .writes "b" [.measure "len"], by decide +kernel, rfl, fun _ => rfl, rfl,
        [.measure Layout.len], rfl, goes, fun _ => ⟨goes, (fun h => nomatch h), fun _ => ⟨_, List.mem_cons_self⟩⟩⟩
  contracts := by intro _ _ _ _ h; cases h
  selects := by
    intro r mem
    change r ∈ [({ path := [], selection := .window "next" } : RowRegion),
      { path := [], selection := .measure "len" }] at mem
    rcases List.mem_cons.mp mem with rfl | mem
    · refine ⟨trivial, fun b h => ?_⟩
      cases h
      exact ⟨selects reads, fun _ _ => trivial⟩
    · cases List.mem_singleton.mp mem
      refine ⟨trivial, fun b h => ?_⟩
      cases h
      exact ⟨rfl, trivial⟩
  ranges := by intro h; cases h

theorem reference_param (x : String) (ty : T)
    (mem : (x, ty, true) ∈ [("a", T.ref window, true), ("b", T.ref window, true),
      ("i", u64, false), ("j", u64, false)]) :
    (x = "a" ∧ ty = T.ref window) ∨ (x = "b" ∧ ty = T.ref window) := by
  simpa using mem

theorem listed : SuppliedRegions (signature reads) typeOf (callee row) atCall where
  views := sameDeclaration
  ranges := by decide +kernel
  listed := by
    intro x ty mem
    rcases reference_param x ty mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨FTy.record, ⟨refP "a", List.mem_cons_self, rfl, rfl⟩, rfl, indexListed⟩
    · exact ⟨FTy.record, ⟨refP "b", List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩, rfl, writesListed⟩

/-- Misreading an ordinary reference as a range would drop its length
from the contract footprint even with identical names and types. -/
theorem wrong_range_mode : ¬ SuppliedRegions (signature reads) typeOf
    { callee row with params := [{ refP "a" with mode := .rangeRef }, refP "b", valP "i", valP "j"] } atCall := by
  intro h
  exact absurd (h.ranges { refP "a" with mode := .rangeRef } List.mem_cons_self) (by decide +kernel)

theorem length_not_listed : ¬ SuppliedRegions (signature lengthRead) typeOf (callee row) atCall := by
  intro bad
  exact absurd (bad.views.reads "a") (by decide +kernel)

end CheckedWindow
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

/-- The callee sees the same window through both entry references. -/
def enteredStore : Store :=
  storeOf [("w", filled), (entryName "a", .ref (pl "w")), (entryName "b", .ref (pl "w"))]

def leftPath : RPlace FTy := ⟨.refParam "a", [stepOf (.index "i")]⟩
def rightPath : RPlace FTy := ⟨.refParam "b", [stepOf (.index "j")]⟩
def offsetsAtEntry : Valuation := (realization true 0 2).val (machine filled) frame

#guard ((answers true).withRow (callee row)).pr (.apart leftPath rightPath)
#guard leftPath.heldAt (answers true).tc offsetsAtEntry enteredStore act0
#guard !rightPath.heldAt (answers true).tc offsetsAtEntry enteredStore act0
-- The row's separation concerns positions that stand. Here j is past the end.
#guard !(Query.apart leftPath rightPath).holds (answers true).tc offsetsAtEntry enteredStore act0
#guard (Query.apart leftPath rightPath).answerHolds (answers true).tc offsetsAtEntry enteredStore act0
#guard (Query.apart rightPath leftPath).answerHolds (answers true).tc offsetsAtEntry enteredStore act0

-- A header key may vary without changing the two ordinary positions.
def changedKeys : Valuation := fun i => if i.keyed then offsetsAtEntry i + 1 else offsetsAtEntry i

#guard changedKeys (.header 0 "$keys" (.binding "r") [] 0) !=
  offsetsAtEntry (.header 0 "$keys" (.binding "r") [] 0)

example : ¬ KeyVals offsetsAtEntry (fun i => offsetsAtEntry i + 1) := by
  intro h
  exact Nat.succ_ne_self _ (h (.at 0) rfl)

example : SamePositions changedKeys offsetsAtEntry leftPath.steps leftPath.steps ∧
    (Query.apart leftPath rightPath).answerHolds (answers true).tc changedKeys enteredStore act0 = true := by
  have keys : KeyVals offsetsAtEntry changedKeys := by
    intro i plain
    simp only [changedKeys, plain, Bool.false_eq_true, ite_false]
  exact ⟨CallProof.samePositionsOfKeys keys (by decide +kernel), by decide +kernel⟩

-- Live indices still have to select different slots.
#guard !(Query.apart leftPath rightPath).answerHolds (answers true).tc
  ((realization true 0 0).val (machine filled) frame) enteredStore act0
#guard (Query.apart leftPath rightPath).answerHolds (answers true).tc
  ((realization true 0 1).val (machine filled) frame) enteredStore act0

-- The same implication works for every parameter in order and for just
-- the parameters kept after an overlap. Here the row names both roots.
example (v : Valuation) (st : Store)
    (rows : RowApartOn (fun _ => True) (callee row) (answers true) v st act0) :
    (Query.apart leftPath rightPath).answerHolds (answers true).tc v st act0 = true :=
  CallProof.rowAnswer (p := leftPath) (q := rightPath) rows (fun _ _ _ _ => ⟨trivial, trivial⟩) (by decide +kernel)

example (m : Machine Nat) (v : Valuation)
    (rows : RowApartOn (ParamKept m (callee row)) (callee row) (answers true) v m.store act0) :
    (Query.apart leftPath rightPath).answerHolds (answers true).tc v m.store act0 = true := by
  apply CallProof.rowAnswer (p := leftPath) (q := rightPath) rows
  · intro x y hx hy
    change SRoot.refParam "a" = .refParam x at hx
    change SRoot.refParam "b" = .refParam y at hy
    cases hx
    cases hy
    exact ⟨.inl ⟨ent .reads "a" [.index "i"], .head _, rfl⟩,
      .inl ⟨ent .writes "b" [.index "j"], .tail _ (.head _), rfl⟩⟩
  · decide +kernel

theorem views : CallViewsAgree "grow" (sig reads writes) typeOf (callee row) where
  params := by decide +kernel
  modes := by decide +kernel
  types := by decide +kernel
  reads := reads_agree (by decide +kernel) (by decide +kernel)
  writes := by decide +kernel
  regions := by decide +kernel
  contract := by decide +kernel

theorem judged : ArgumentsApart (realization true 0 2) (machine filled) frame "main" 0 (site "w" "w") (callee row)
    (args 0 2) :=
  argumentsApart_of (by decide +kernel)

theorem entered :
    comparedApart (windows reads writes) (sig reads writes) (store filled) (params reads writes 0 2) = true :=
  comparedApart_of_apart judged (by decide +kernel)

end Ring

/-! ## A write of the window a lookup was made in

The row is `reads(a[i]), writes(b)`, `i` being 2 in a window of one element.
`a[2]` does not stand, so no place of it is compared, and the write of `b`
covers the window the lookup was made in. `around` alone refuses the call, and
so do the states. -/
namespace WholeWindow

def writes : List (String × RowRegion) := [("b", { path := [] })]
def row : EffRow := [ent .reads "a" [.index "i"], ent .writes "b" []]

#guard pairsApart false (realization true 2 1) (machine Grow.filled) (site "w" "w") (callee row)
#guard positionsHold (realization true 2 1) (machine Grow.filled) (site "w" "w") (callee row) (args 2 1)
#guard !comparedApart (windows Grow.reads writes) (sig Grow.reads writes) (store Grow.filled)
  (params Grow.reads writes 2 1)

theorem refused : ¬ ArgumentsApart (realization true 2 1) (machine Grow.filled) frame "main" 0 (site "w" "w")
    (callee row) (args 2 1) :=
  fun h => absurd (around_decided h) (by decide +kernel)

end WholeWindow

/-! ## A function that passes its parameters on

`g(a, b, i, j)` with the row `reads(a[i]), writes(b)` calls a function of the
same row with its own parameters. Its row alone tells the two apart: every
caller compared `a[i]` with `b`. With `i` 2 and a window of one element, `a[2]`
does not stand at the inner call, and the write of `b` clears the window the
lookup is made in. Passed one window for both, which no caller may do, the same
inner call is refused. -/
namespace PassedOn

def onward : CallSite :=
  { callee := "grow", args := [.ref [⟨.refParam "a", []⟩], .ref [⟨.refParam "b", []⟩],
    .byValue false none [] "i", .byValue false none [] "j"] }

/-- `g`'s activation, with `a` at `w` and `b` at the binding `second`. -/
def inner (second : String) : Machine Nat :=
  { store := storeOf [("w", Grow.filled), ("v", Grow.filled), (entryName "a", .ref (pl "w")),
      (entryName "b", .ref (pl second))] }

def element : CodePath := ⟨.refParam "a", [.index "i"]⟩

-- EFF-5 accepts the inner call by the row's answer, and not without it.
#guard (eff5Check ((answers false).withRow (callee WholeWindow.row)) (callee WholeWindow.row) onward).isNone
#guard (eff5Check (answers false) (callee WholeWindow.row) onward).isSome
-- It refuses the outer call that passes one window twice.
#guard (eff5Check (answers false) (callee WholeWindow.row) (site "w" "w")).isSome
#guard (eff5Check (answers false) (callee WholeWindow.row) (site "w" "v")).isNone
#guard !(realization false 2 1).standsAt (inner "v") frame "main" 0 element
#guard (realization false 2 1).standsAt (inner "v") frame "main" 0 (element.upTo 0)

theorem judged : ArgumentsApart (realization false 2 1) (inner "v") frame "main" 0 onward (callee WholeWindow.row)
    (args 2 1) :=
  argumentsApart_of (by decide +kernel)

#guard pairsApart false (realization false 2 1) (inner "w") onward (callee WholeWindow.row)
#guard positionsHold (realization false 2 1) (inner "w") onward (callee WholeWindow.row) (args 2 1)

theorem refused : ¬ ArgumentsApart (realization false 2 1) (inner "w") frame "main" 0 onward (callee WholeWindow.row)
    (args 2 1) :=
  fun h => absurd (around_decided h) (by decide +kernel)

end PassedOn

/-! ## A position that has another value than the one passed

The call of `Grow` with 0 passed for `i`, by a realization that gives the
position 2. `positions` alone refuses it. -/
namespace OtherPosition

#guard pairsApart false (realization true 2 1) (machine Grow.filled) (site "w" "w") (callee Grow.row)
#guard aroundHolds (realization true 2 1) (machine Grow.filled) (site "w" "w") (callee Grow.row)

theorem refused : ¬ ArgumentsApart (realization true 2 1) (machine Grow.filled) frame "main" 0 (site "w" "w")
    (callee Grow.row) (args 0 1) :=
  fun h => absurd (positions_decided h) (by decide +kernel)

end OtherPosition

/-! ## An argument the source does not pass

The step passes `w` for both references. A node that names `v` for the second
reads the same boundary, so `CallReading` has nothing to refuse, and EFF-5's
judgment is of another call: it accepts the row that clashes. The realization
of the call's arguments is what refuses the node. -/
namespace OtherArgument

def places : CodePath → List Place := (realization true 0 0).placesAt (machine Grow.filled) frame "main" 0

/-- Whether each reference passed selects the places of the path the node
names for it. -/
def selected (s : CallSite) : Bool :=
  (s.args.zip (args 0 0)).all fun (a, x) => match a with
    | .ref paths => paths.any fun p => x.2.targets == some (places p)
    | _ => true

#guard selected (site "w" "w")
#guard !selected (site "w" "v")
#guard (eff5Check (answers true) (callee [ent .reads "a" [], ent .writes "b" []]) (site "w" "w")).isSome
#guard (eff5Check (answers true) (callee [ent .reads "a" [], ent .writes "b" []]) (site "w" "v")).isNone

theorem refused (prog : Prog FTy Clause) : ¬ RefArgsRealized prog places (site "w" "v") (args 0 0) := by
  intro h
  obtain ⟨⟨x, hx, at_⟩, _⟩ := h.2 1 [loc "v"] (.ref (pl "w")) rfl rfl
  cases List.mem_singleton.mp hx
  exact absurd at_ (by decide +kernel)

end OtherArgument

/-! ## What a call through a formal compares (#2261)

The rows of `join` and `append` in fn4-pos-append-gives-the-sum-of-the-lengths,
on the two windows of this fixture. This isolates the row comparisons,
leaving out the contracts. The case's main never calls use_append. -/
namespace BoundAppend

def through : CallSite := { callee := "join", args := [.ref [loc "w"], .ref [loc "v"]] }

def whole : Boundary FTy Clause :=
  bnd [refP "to", refP "from"] [ent .writes "to" [], ent .writes "from" []]

def parts (x y : String) : Boundary FTy Clause :=
  bnd [refP x, refP y] [ent .writes x [.part .free], ent .writes x [.measure "len"],
    ent .writes y [.part .filled], ent .writes y [.measure "len"]]

open StateProof.SuppliedComparison

private def measureRead (x m : String) : FootRead := ⟨x, [.plain (.measure m)]⟩

private def room (dst src : String) : Clause :=
  ⟨[measureRead src "len", measureRead dst "cap", measureRead dst "len"]⟩

/-- The formal's sum reads the final length and the two entry lengths. -/
def joinBoundary : Boundary FTy Clause :=
  { whole with
    requires := [room "to" "from"]
    ensures := [⟨[measureRead "to" "len", measureRead "to" "len", measureRead "from" "len"]⟩] }

/-- The three guarantees in the supplied declaration, in order. -/
def appendBoundary : Boundary FTy Clause :=
  { parts "destination" "source" with
    supplied := true
    requires := [room "destination" "source"]
    ensures := [⟨[measureRead "destination" "len", measureRead "destination" "len"]⟩,
      ⟨[measureRead "destination" "len", measureRead "source" "len"]⟩, ⟨[measureRead "source" "len"]⟩] }

theorem refinement : agrees appendBoundary joinBoundary through.args = true := by decide +kernel

#guard !agrees appendBoundary { joinBoundary with row := [ent .writes "to" []] } through.args
#guard !agrees appendBoundary
  { joinBoundary with row := [ent .writes "to" [], ent .reads "from" []] } through.args
-- Narrow the row to exactly the four writes. Only the clause can
-- supply the missing cap read now.
#guard agrees appendBoundary { joinBoundary with row := (parts "to" "from").row } through.args
#guard !agrees appendBoundary (parts "to" "from") through.args
#guard !agrees appendBoundary
  { joinBoundary with row := (parts "to" "from").row, params := [refP "from", refP "to"] } through.args

def suppliedArgs : List (String × Held) :=
  [("destination", .ref (pl "w")), ("source", .ref (pl "v")),
   (entryName "destination", .ref (pl "w")), (entryName "source", .ref (pl "v"))]

theorem judged : ArgumentsApart (realization true 0 0) (machine Grow.filled) frame "main" 0 through whole
    suppliedArgs :=
  argumentsApart_of (by decide +kernel)

def picksLength (b : Boundary FTy Clause) (name : String) : Bool :=
  chosen (realization true 0 0) (machine Grow.filled) frame "main" 0 through b
    [{ argument := name, place := (pl "w").below [Layout.len], writes := true,
       declared := some { path := [], selection := .measure "len" } }]

-- Equal declarations work. Renaming alone and widening alone each break
-- the exact correspondence even though the same whole window covers len.
#guard picksLength (parts "destination" "source") "destination"
#guard !picksLength (parts "to" "from") "destination"
#guard !picksLength whole "to"
#guard !picksLength whole "destination"
#guard (pl "w").covers ((pl "w").below [Layout.len])

-- Each slot/length pair within an actual argument needs its own reason.
#guard (comparedPairs (whole.substRow through.args) [] []).length == 1
#guard (comparedPairs ((parts "destination" "source").substRow through.args) [] []).length == 6

/-- The slot can be any populated source or free destination slot.
The formal has no second effect for this argument. -/
def slotWrite (p : Place) (i : Nat) : ComparedPart :=
  { argument := "source", place := p.below [Layout.slots, i], writes := true,
    declared := some { path := [], selection := .window "filled" } }

def lengthWrite (p : Place) : ComparedPart :=
  { argument := "source", place := p.below [Layout.len], writes := true,
    declared := some { path := [], selection := .measure "len" } }

theorem slot_length (p : Place) (i : Nat) :
    (slotWrite p i).compatible (lengthWrite p) = true ∧
    (lengthWrite p).compatible (slotWrite p i) = true ∧
    { slotWrite p i with place := p, writes := false, support := true }.compatible (lengthWrite p) = true := by
  have slot : Branch p [] Layout.slots [i] (slotWrite p i) := ov_covers_refl _
  have len : Branch p [] Layout.len [] (lengthWrite p) := ov_covers_refl _
  exact ⟨window_compatible slot len (by decide), window_compatible len slot (by decide),
    window_compatible (u := Layout.slots) (xs := [i]) (by exact ⟨rfl, rfl⟩) len (by decide)⟩

-- A redirected length write onto the slot cannot use the same reasoning.
#guard !(slotWrite (pl "v") 0).compatible
  { lengthWrite (pl "v") with place := (pl "v").below [Layout.slots, 0] }

end BoundAppend

end ComparedCalls
