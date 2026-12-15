import Fixtures.Lowering

/-!
# `SuffixJudgmentSound` as part 5c1 stated it (part L4, block D's part 5c3)

`SuffixJudgmentSound` (`Whitefoot/OwnProofs/Interface.lean`) says that where
the judgment of two covers of one target identity separates their suffixes,
the two walks from one selection, each step bounded (`stepsFrom`), through
storage of [WIN-1]'s shape (`shapedFrom`), select places that do not overlap.
The first three cases meet every premise with the judgment's answers read
from the store itself (`pr := Query.holds`) and have both walks select one
place:

- `duplicateElements`: the start is a selection of elements that names one
  slot twice. The judgment separates two subscripts by `elemsDistinct` of the
  cover's anchor, which says nothing of where the start's elements came from.
- `overlappingSegments`: two segments of one run share an element. The
  table's cells are lawful (`LawfulCells`), which bounds each segment's extent
  by the element total but does not keep two segments apart.
- `indexIntoSegments`: two subscripts below a run of segments' `len`, which
  counts segments and exceeds its capacity, select one slot. `shapedFrom` asks
  only [WIN-1]'s shape there, while `shapedAt`, which `OverlapSound` reads,
  also asks that the type is not a run of segments.

The final cases concern the two prefix conclusions. They use no segments,
and each starts at one place or at distinct slots of a base.
-/

namespace SuffixCounter

open Kernel

/-- One storage type `0`, injective under `slot`, a run of segments where
`seg`, with extents `ext`, no element type, no range, page or handle. -/
def suffixCells (seg : Bool) (ext : Owned → Nat → Option (Nat × Nat)) (slot : Nat → Nat → Nat → Nat) :
    TypeCells Nat where
  copy _ := false
  drop _ := false
  fields _ := []
  variants _ := []
  elem _ := none
  window _ := true
  subscript _ := { injective := true, reads := false, slot := slot }
  rangeKind _ := none
  pageSize _ := 0
  segmentExtent _ := ext
  segmented _ := seg
  handle _ := false
  primitive _ := false
  releaseAction _ := false
  word := 0

def act0 : ActId := ([], 0)

def anchor0 : RPlace Nat := ⟨.binding "x", []⟩

def tid : Nat × String := (0, "r")

def word (n : Int) : Owned := .int 64 false n

/-- The judgment's answers in a store: exactly what holds there. -/
def holdsIn (tc : TypeCells Nat) (store : Store) : Query Nat → Bool :=
  fun q => q.holds tc Sym.own store act0

/-- A case of the statement's premises in which the two walks give one
selection `x` with a place `w`, while the judgment says the suffixes do not
overlap, refutes the statement. -/
theorem refutes {tc : TypeCells Nat} (hl : LawfulCells tc) (store : Store) (sel x : Sel)
    (s s' : List (StepR Nat)) (w : Place) (hwf : rangesWellFormed store = true)
    (h₁ : shapedFrom tc Sym.own store sel s = true) (h₂ : shapedFrom tc Sym.own store sel s' = true)
    (e₁ : stepsFrom tc Sym.own store sel s = some x) (e₂ : stepsFrom tc Sym.own store sel s' = some x)
    (hj : overlapsLoc tc (holdsIn tc store) (.cover anchor0 tid s) (.cover anchor0 tid s') = false)
    (hw : w ∈ x.places) : ¬ SuffixJudgmentSound := by
  intro h
  have hc := (h Nat tc (holdsIn tc store) Sym.own store act0 sel x x anchor0 anchor0 tid s s' hl hwf
    (fun _ hq => hq) h₁ h₂ e₁ e₂).2.2 hj
  have hov := (hc w hw).1 w hw
  have hr : w.covers w = true := ov_covers_refl w
  simp [Place.overlaps, hr] at hov

/-! ## A start whose elements name one slot twice -/

section duplicateElements

def tcA : TypeCells Nat := suffixCells false (fun _ _ => none) (fun _ _ i => i)

def storeA : Store := {}

def baseA : Place := Place.binding act0 "x"

def slotA : Place := baseA.below [Layout.slots, 0]

def selA : Sel := .elems baseA [slotA, slotA]

def sA : List (StepR Nat) := [.index 0 0]

def sA' : List (StepR Nat) := [.index 0 1]

#guard rangesWellFormed storeA
#guard shapedFrom tcA Sym.own storeA selA sA && shapedFrom tcA Sym.own storeA selA sA'
#guard (stepsFrom tcA Sym.own storeA selA sA).map Sel.places == some [slotA]
#guard (stepsFrom tcA Sym.own storeA selA sA').map Sel.places == some [slotA]
#guard overlapsLoc tcA (holdsIn tcA storeA) (.cover anchor0 tid sA) (.cover anchor0 tid sA') == false

theorem lawfulA : LawfulCells tcA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ h
    exact h
  · intro _ h
    simp [tcA, suffixCells] at h
  · intro _ h
    exact absurd rfl h
  · intro _ h
    simp [tcA, suffixCells] at h
  · intro _ h
    simp [tcA, suffixCells] at h
  · intro _ _
    rfl

theorem suffixJudgment_duplicateElements : ¬ SuffixJudgmentSound :=
  refutes lawfulA storeA selA (.one slotA) sA sA' slotA (by decide) (by decide) (by decide) rfl rfl
    (by decide) (by simp [Sel.places])

end duplicateElements

/-! ## Two segments that share an element -/

section overlappingSegments

private theorem totalFromSecond (heap : Bool) (tag : Nat) (ps : Parts) :
    storedTotal (.agg heap tag ps) =
      match ps.get? 0, ps.get? 1 with
      | some (some _), some (some (.int _ _ n)) => some n.toNat
      | _, _ => none := by
  cases ps with
  | full x r =>
    cases r with
    | full y _ => cases y <;> rfl
    | _ => rfl
  | _ => rfl

private theorem totalKept {v v' : Owned} {j : Nat} {s : Path} {w : Option Owned}
    (h : v.setAt (Layout.slots :: j :: s) w = some v') : storedTotal v = storedTotal v' := by
  cases v with
  | agg heap tag ps =>
    rw [Owned.setAt] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    obtain ⟨ps', hs, rfl⟩ := WinFacts.map_some h
    rw [totalFromSecond, totalFromSecond, WinFacts.get?_set?_ne _ _ _ _ 0 hs (by decide),
      WinFacts.get?_set?_ne _ _ _ _ 1 hs (by decide)]
  | _ => simp [Owned.setAt] at h

/-- Every segment of a run with elements is its first element. -/
def extB (v : Owned) (_ : Nat) : Option (Nat × Nat) :=
  (storedTotal v).bind fun n => if n = 0 then none else some (0, 1)

def tcB : TypeCells Nat := suffixCells true extB (fun _ _ i => i)

/-- Two segments over one element: `len` 2 segments, `cap` 1 element. -/
def runB : Owned :=
  .agg true 0 (.full (word 2) (.full (word 1) (.full (word 0)
    (.full (.agg false 0 (.full (word 7) .nil)) (.full (.agg false 0 (.full (word 1) .nil)) .nil)))))

def storeB : Store := { roots := [(.binding act0 "s", .owned runB)] }

def selB : Sel := .one (Place.binding act0 "s")

def slotB : Place := (Place.binding act0 "s").below [Layout.slots, 0]

def sB : List (StepR Nat) := [.segment 0 0]

def sB' : List (StepR Nat) := [.segment 0 1]

#guard windowShaped tcB 0 runB
#guard rangesWellFormed storeB
#guard shapedFrom tcB Sym.own storeB selB sB && shapedFrom tcB Sym.own storeB selB sB'
#guard (stepsFrom tcB Sym.own storeB selB sB).map Sel.places == some [slotB]
#guard (stepsFrom tcB Sym.own storeB selB sB').map Sel.places == some [slotB]
#guard overlapsLoc tcB (holdsIn tcB storeB) (.cover anchor0 tid sB) (.cover anchor0 tid sB') == false

theorem lawfulB : LawfulCells tcB := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ h
    exact h
  · intro _ h
    simp [tcB, suffixCells] at h
  · intro _ h
    exact absurd rfl h
  · intro _ h
    simp [tcB, suffixCells] at h
  · intro _ _
    refine ⟨rfl, ?_, ?_⟩
    · intro v i a b _ he
      change extB v i = some (a, b) at he
      unfold extB at he
      cases hn : storedTotal v with
      | none => simp [hn] at he
      | some n =>
        rw [hn] at he
        by_cases h0 : n = 0
        · simp [h0] at he
        · simp [h0] at he
          obtain ⟨h1, h2⟩ := he
          subst h1
          subst h2
          exact ⟨n, rfl, Nat.zero_le _, Nat.pos_of_ne_zero h0⟩
    · intro v v' _ _ _ h i
      change extB v i = extB v' i
      unfold extB
      rw [totalKept h]
  · intro _ _
    rfl

theorem suffixJudgment_overlappingSegments : ¬ SuffixJudgmentSound :=
  refutes lawfulB storeB selB (.elems (Place.binding act0 "s") [slotB]) sB sB' slotB (by decide) (by decide)
    (by decide) rfl rfl (by decide) (by simp [Sel.places])

end overlappingSegments

/-! ## Subscripts below a run of segments' `len` -/

section indexIntoSegments

def tcC : TypeCells Nat := suffixCells true (fun _ _ => none) (fun _ c i => i % c)

/-- A run of 3 segments, one of them empty, over 2 elements. -/
def runC : Owned :=
  .agg true 0 (.full (word 3) (.full (word 2) (.full (word 0)
    (.full (.agg false 0 (.full (word 7) (.full (word 8) .nil)))
      (.full (.agg false 0 (.full (word 1) (.full (word 0) (.full (word 1) .nil)))) .nil)))))

def storeC : Store := { roots := [(.binding act0 "s", .owned runC)] }

def selC : Sel := .one (Place.binding act0 "s")

def slotC : Place := (Place.binding act0 "s").below [Layout.slots, 0]

def sC : List (StepR Nat) := [.index 0 0]

def sC' : List (StepR Nat) := [.index 0 2]

#guard windowShaped tcC 0 runC
#guard rangesWellFormed storeC
#guard shapedFrom tcC Sym.own storeC selC sC && shapedFrom tcC Sym.own storeC selC sC'
#guard (stepsFrom tcC Sym.own storeC selC sC).map Sel.places == some [slotC]
#guard (stepsFrom tcC Sym.own storeC selC sC').map Sel.places == some [slotC]
#guard overlapsLoc tcC (holdsIn tcC storeC) (.cover anchor0 tid sC) (.cover anchor0 tid sC') == false

theorem lawfulC : LawfulCells tcC := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ c n hn i k hi hk h
    change i % c = k % c at h
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  · intro _ h
    simp [tcC, suffixCells] at h
  · intro _ h
    exact absurd rfl h
  · intro _ h
    simp [tcC, suffixCells] at h
  · intro _ _
    refine ⟨rfl, ?_, ?_⟩
    · intro _ _ _ _ _ he
      simp [tcC, suffixCells] at he
    · intro _ _ _ _ _ _ _
      rfl
  · intro _ _
    rfl

theorem suffixJudgment_indexIntoSegments : ¬ SuffixJudgmentSound :=
  refutes lawfulC storeC selC (.one slotC) sC sC' slotC (by decide) (by decide) (by decide) rfl rfl
    (by decide) (by simp [Sel.places])

end indexIntoSegments

/-! ## Depth when the target already selects elements

An index among captured elements selects at their own level. The suffix's
level count starts with no preceding step, so it counts the index as a
descent. The empty suffix already selects the very same slot. -/

def singleSlot : Sel := .elems baseA [slotA]

#guard rangeHeldOk (baseA.root, .range baseA [slotA])
#guard levelsOf sA == 1
#guard mayPrefixOrSelf tcA (holdsIn tcA storeA) (.cover anchor0 tid sA) (.cover anchor0 tid [])

theorem suffixJudgment_rangeStart : ¬ SuffixJudgmentSound := by
  intro h
  have hc := (h Nat tcA (holdsIn tcA storeA) Sym.own storeA act0 singleSlot (.one slotA) singleSlot
    anchor0 anchor0 tid sA [] lawfulA (by decide) (fun _ hq => hq) (by decide) rfl rfl rfl).2.1
  have bad := (hc (by decide) slotA (by simp [Sel.places])).1 slotA (by simp [singleSlot, Sel.places])
  simp [ov_covers_refl] at bad

/-! ## A step into the slots aggregate beside an index

Both suffixes have one level. A field adds one path component and an
index adds two. The premises impose no common layout on the two steps. -/

def oneWindow : Owned :=
  .agg true 0 (.full (word 1) (.full (word 1) (.full (word 0)
    (.full (.agg false 0 (.full (word 7) .nil)) .nil))))

def windowStore : Store := { roots := [(baseA.root, .owned oneWindow)] }

def slotsField : List (StepR Nat) := [.field Layout.slots]

def slotsPlace : Place := baseA.below [Layout.slots]

#guard !tcA.segmented 0 && windowShaped tcA 0 oneWindow
#guard levelsOf slotsField == levelsOf sA
#guard mayProperPrefix tcA (holdsIn tcA windowStore) (.cover anchor0 tid slotsField) (.cover anchor0 tid sA)
#guard machineRel.properPrefix slotsPlace slotA

theorem suffixJudgment_slotsField : ¬ SuffixJudgmentSound := by
  intro h
  have hc := (h Nat tcA (holdsIn tcA windowStore) Sym.own windowStore act0 (.one baseA) (.one slotsPlace)
    (.one slotA) anchor0 anchor0 tid slotsField sA lawfulA (by decide) (fun _ hq => hq)
    (by decide) (by decide) rfl rfl).1
  have bad := (hc (by decide) slotsPlace (by simp [Sel.places])).1 slotA (by simp [Sel.places])
  have yes : machineRel.properPrefix slotsPlace slotA = true := by decide
  rw [yes] at bad
  contradiction

/-! ## A referent step that changes the selection at level zero

The store's only binding holds an empty range based at the binding itself.
The check on stored ranges tests the elements alone. A referent step reaches
the range while the empty suffix selects its base. -/

def rangeStore : Store := { roots := [(baseA.root, .range baseA [])] }

def referent : List (StepR Nat) := [.deref]

#guard rangesWellFormed rangeStore
#guard levelsOf referent == 0
#guard mayProperPrefix tcA (holdsIn tcA rangeStore) (.cover anchor0 tid []) (.cover anchor0 tid referent)

theorem suffixJudgment_referentBase : ¬ SuffixJudgmentSound := by
  intro h
  have hc := (h Nat tcA (holdsIn tcA rangeStore) Sym.own rangeStore act0 (.one baseA) (.one baseA)
    (.elems baseA []) anchor0 anchor0 tid [] referent lawfulA (by decide) (fun _ hq => hq)
    rfl (by decide) rfl rfl).1
  have bad := (hc (by decide) baseA (by simp [Sel.places])).2 baseA (by simp [Sel.base?])
  simp [ov_covers_refl] at bad

/-! The name used as the prefix judgment's initial base can have a length
in a store quantified over by the statement. -/

#guard partIndex (holdsIn tcA { roots := [(.binding act0 "", .owned oneWindow)] })
  ⟨.binding "", []⟩ .next 0 == .separates

/-! ## Prefix boundaries below a captured range

Re-slicing and indexing still select the original slot. A field of that
slot is deeper. An empty subrange keeps its base even when the judgment
separates it from the index. -/

def reslicedIndex : List (StepR Nat) := [.range 0 0 1, .index 0 0]

def emptySlice : List (StepR Nat) := [.range 0 0 0]

#guard (stepsFrom tcA Sym.own storeA singleSlot reslicedIndex).map Sel.places == some [slotA]
#guard mayPrefixOrSelf tcA (holdsIn tcA storeA) (.cover anchor0 tid reslicedIndex) (.cover anchor0 tid [])
#guard !mayProperPrefix tcA (holdsIn tcA storeA) (.cover anchor0 tid sA) (.cover anchor0 tid reslicedIndex)
#guard mayProperPrefix tcA (holdsIn tcA storeA) (.cover anchor0 tid sA) (.cover anchor0 tid (sA ++ [.field 0]))
#guard !mayPrefixOrSelf tcA (holdsIn tcA storeA) (.cover anchor0 tid (sA ++ [.field 0])) (.cover anchor0 tid [])
#guard (stepsFrom tcA Sym.own storeA singleSlot emptySlice).map Sel.places == some []
#guard (stepsFrom tcA Sym.own storeA singleSlot emptySlice).bind Sel.base? == some baseA
#guard !mayPrefixOrSelf tcA (holdsIn tcA storeA) (.cover anchor0 tid sA) (.cover anchor0 tid emptySlice)

/-! ## Proper ancestry versus equality [REF-2]

The indexed slot is below the slots aggregate. Two field steps reach
that same slot, so only consumption or release uses the equality case. -/

#guard !mayProperPrefix tcA (holdsIn tcA windowStore)
  (.cover anchor0 tid sA) (.cover anchor0 tid slotsField)

def firstSlotByFields : List (StepR Nat) := slotsField ++ [.field 0]

#guard (stepsFrom tcA Sym.own windowStore (.one baseA) firstSlotByFields).map Sel.places == some [slotA]
#guard !mayProperPrefix tcA (holdsIn tcA windowStore)
  (.cover anchor0 tid firstSlotByFields) (.cover anchor0 tid sA)
#guard mayPrefixOrSelf tcA (holdsIn tcA windowStore)
  (.cover anchor0 tid firstSlotByFields) (.cover anchor0 tid sA)

/-! Even at unknown depth, distinct fields after a common referent step
separate both comparisons [OWN-7]. -/

#guard !mayProperPrefix tcA (holdsIn tcA storeA)
  (.cover anchor0 tid [.deref, .field 0]) (.cover anchor0 tid [.deref, .field 1])
#guard !mayPrefixOrSelf tcA (holdsIn tcA storeA)
  (.cover anchor0 tid [.deref, .field 0]) (.cover anchor0 tid [.deref, .field 1])

end SuffixCounter
