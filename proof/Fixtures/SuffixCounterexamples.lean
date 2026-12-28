import Fixtures.Lowering

/-!
# Suffix separation and ancestry under one target identity (L4, block D)

The first three pairs select the same slot despite a disjoint answer.
Each violates a different premise of `SuffixJudgmentSound`: distinct
starting slots, ordered segment extents or the storage shape for an index.
The prefix cases check the answers against actual selections, including
the base of a range with no elements.
-/

namespace SuffixCounter

open Kernel

/-- One storage type `0`, injective under `slot`, a run of segments where
`seg` and a window otherwise, with extents `ext`, no element type, no range, page or handle. -/
def suffixCells (seg : Bool) (ext : Owned → Nat → Option (Nat × Nat)) (slot : Nat → Nat → Nat → Nat) :
    TypeCells Nat where
  copy _ := false
  dropStatus _ := .unavailable
  fields _ := []
  variants _ := []
  elem _ := none
  window _ := !seg
  subscript _ := { injective := true, reads := false, slot := slot }
  rangeKind _ := none
  pageSize _ := 0
  segmentExtent _ := ext
  segmented _ := seg
  handle _ := false
  primitive t := t == 1
  scalar t v := t == 1 && v.isInt 64 false
  releaseAction _ := false
  word := 1
  size _ := none
  noValue _ := false

def act0 : ActId := ([], 0)

def anchor0 : RPlace Nat := ⟨.binding "x", []⟩

def tid : Nat × String := (0, "r")

def word (n : Int) : Owned := .int 64 false n

/-- The judgment's answers in a store: exactly what holds there. -/
def holdsIn (tc : TypeCells Nat) (store : Store) : Query Nat → Bool :=
  fun q => q.holds tc Sym.own store act0

/-! ## A start whose elements name one slot twice -/

section duplicateElements

def tcA : TypeCells Nat := suffixCells false (fun _ _ => none) (fun _ _ i => i)

def storeA : Store := {}

def baseA : Place := Place.binding act0 "x"

def slotA : Place := baseA.below [Layout.slots, 0]

def selA : Sel := .elems baseA.run [slotA, slotA]

def sA : List (StepR Nat) := [.index 0 0]

def sA' : List (StepR Nat) := [.index 0 1]

#guard rangesWellFormed storeA
#guard shapedFrom tcA Sym.own storeA selA sA && shapedFrom tcA Sym.own storeA selA sA'
#guard (stepsFrom tcA Sym.own storeA selA sA).map Sel.places == some [slotA]
#guard (stepsFrom tcA Sym.own storeA selA sA').map Sel.places == some [slotA]
#guard overlapsLoc tcA (holdsIn tcA storeA) (.cover anchor0 tid sA false) (.cover anchor0 tid sA' false) == false

theorem lawfulA : LawfulCells tcA := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, fun _ _ => ⟨rfl, rfl⟩, fun _ => rfl⟩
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
    exact ⟨rfl, rfl⟩

#guard !selA.wellFormed
#guard !(Loc.cover anchor0 tid [] false).readsBelow tcA Sym.own storeA (fun _ => some selA)
  (.range baseA.run [slotA, slotA])

end duplicateElements

/-! ## Two segments that share an element -/

section overlappingSegments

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
#guard overlapsLoc tcB (holdsIn tcB storeB) (.cover anchor0 tid sB false) (.cover anchor0 tid sB' false) == false

theorem overlappingNotLawful : ¬ LawfulCells tcB := by
  intro h
  have bad := h.segmentExtent_ordered 0 (by decide) runB 0 1 0 1 0 1 (by decide) rfl rfl
  omega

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
#guard !shapedFrom tcC Sym.own storeC selC sC
#guard !shapedFrom tcC Sym.own storeC selC sC'
-- The raw slot map wraps. Neither ordinary index may be formed or
-- replayed on storage whose length counts segments.
#guard (selStep tcC Sym.own storeC selC (.index 0 0)).map Sel.places == some [slotC]
#guard (selStep tcC Sym.own storeC selC (.index 0 2)).map Sel.places == some [slotC]
#guard (stepsFrom tcC Sym.own storeC selC sC).isNone
#guard (stepsFrom tcC Sym.own storeC selC sC').isNone
#guard overlapsLoc tcC (holdsIn tcC storeC) (.cover anchor0 tid sC false) (.cover anchor0 tid sC' false) == false

theorem lawfulC : LawfulCells tcC := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, fun _ h => absurd h Bool.false_ne_true, fun _ => rfl⟩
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
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ he
      simp [tcC, suffixCells] at he
    · intro _ _ _ _ _ _ _
      rfl
    · intro _ _ _ _ _ _ _ _ he
      cases he
  · intro _ _
    exact ⟨rfl, rfl⟩

end indexIntoSegments

/-! ## Depth when the target already selects elements

An index among captured elements selects at their own level. The suffix's
level count starts with no preceding step, so it counts the index as a
descent. The empty suffix already selects the very same slot. -/

def singleSlot : Sel := .elems baseA.run [slotA]

#guard singleSlot.wellFormed
#guard (Loc.cover anchor0 tid [] false).readsBelow tcA Sym.own storeA (fun _ => some singleSlot)
  (.range baseA.run [slotA])
#guard (stepsFrom tcA Sym.own storeA singleSlot sA).map Sel.places == some [slotA]
#guard (stepsFrom tcA Sym.own storeA singleSlot []).map Sel.places == some [slotA]
#guard levelsOf sA == 1
#guard mayPrefixOrSelf tcA (holdsIn tcA storeA) (.cover anchor0 tid sA false) (.cover anchor0 tid [] false)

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
#guard mayProperPrefix tcA (holdsIn tcA windowStore) (.cover anchor0 tid slotsField false) (.cover anchor0 tid sA false)
#guard machineRel.properPrefix slotsPlace slotA

#guard (stepsFrom tcA Sym.own windowStore (.one baseA) slotsField).map Sel.places == some [slotsPlace]
#guard (stepsFrom tcA Sym.own windowStore (.one baseA) sA).map Sel.places == some [slotA]

/-! ## A referent step that changes the selection at level zero

The store's only binding holds an empty range based at the binding itself.
The check on stored ranges tests the elements alone. A referent step reaches
the range while the empty suffix selects its base. -/

def rangeStore : Store := { roots := [(baseA.root, .range baseA.run [])] }

def referent : List (StepR Nat) := [.deref]

#guard rangesWellFormed rangeStore
#guard levelsOf referent == 0
#guard mayProperPrefix tcA (holdsIn tcA rangeStore) (.cover anchor0 tid [] false) (.cover anchor0 tid referent false)

#guard (stepsFrom tcA Sym.own rangeStore (.one baseA) referent).bind Sel.base? == some baseA.run
#guard (stepsFrom tcA Sym.own rangeStore (.one baseA) []).map Sel.places == some [baseA]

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
#guard mayPrefixOrSelf tcA (holdsIn tcA storeA) (.cover anchor0 tid reslicedIndex false) (.cover anchor0 tid [] false)
#guard !mayProperPrefix tcA (holdsIn tcA storeA) (.cover anchor0 tid sA false) (.cover anchor0 tid reslicedIndex false)
#guard mayProperPrefix tcA (holdsIn tcA storeA) (.cover anchor0 tid sA false) (.cover anchor0 tid (sA ++ [.field 0]) false)
#guard !mayPrefixOrSelf tcA (holdsIn tcA storeA) (.cover anchor0 tid (sA ++ [.field 0]) false) (.cover anchor0 tid [] false)
#guard (stepsFrom tcA Sym.own storeA singleSlot emptySlice).map Sel.places == some []
#guard (stepsFrom tcA Sym.own storeA singleSlot emptySlice).bind Sel.base? == some baseA.run
#guard !mayPrefixOrSelf tcA (holdsIn tcA storeA) (.cover anchor0 tid sA false) (.cover anchor0 tid emptySlice false)

/-! ## Proper ancestry versus equality [REF-2]

The indexed slot is below the slots aggregate. Two field steps reach
that same slot, so only consumption or release uses the equality case. -/

#guard !mayProperPrefix tcA (holdsIn tcA windowStore)
  (.cover anchor0 tid sA false) (.cover anchor0 tid slotsField false)

def firstSlotByFields : List (StepR Nat) := slotsField ++ [.field 0]

#guard (stepsFrom tcA Sym.own windowStore (.one baseA) firstSlotByFields).map Sel.places == some [slotA]
#guard !mayProperPrefix tcA (holdsIn tcA windowStore)
  (.cover anchor0 tid firstSlotByFields false) (.cover anchor0 tid sA false)
#guard mayPrefixOrSelf tcA (holdsIn tcA windowStore)
  (.cover anchor0 tid firstSlotByFields false) (.cover anchor0 tid sA false)

/-! Even at unknown depth, distinct fields after a common referent step
separate both comparisons [OWN-7]. -/

#guard !mayProperPrefix tcA (holdsIn tcA storeA)
  (.cover anchor0 tid [.deref, .field 0] false) (.cover anchor0 tid [.deref, .field 1] false)
#guard !mayPrefixOrSelf tcA (holdsIn tcA storeA)
  (.cover anchor0 tid [.deref, .field 0] false) (.cover anchor0 tid [.deref, .field 1] false)

end SuffixCounter
