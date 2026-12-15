import Whitefoot.TypeProof.Storage
import Whitefoot.StatementsL3
import Whitefoot.OpProof.WindowFacts

/-! # Ownership's premises on the type property table

`rowCellsLawful_of_bounds` derives `LawfulCells` from the rows, using
`SlotMapInjective` for ring offsets and `ExtentBounds` for segment ends.
The other cells and the reader of segment lengths are arbitrary.
-/

namespace Kernel
namespace L3

/-- Rows that offer a range, page or segment mark the slot map injective. -/
private abbrev SelectorsInjective (r : TypeRow) : Prop :=
  (r.origin ≠ .noOrigin → (slotCell r).injective = true) ∧
  (r.subscript.contains .page = true → (slotCell r).injective = true) ∧
  (r.subscript.contains .segmentOffset = true → (slotCell r).injective = true)

private theorem named_selectors {d : DeclId} {cs : List CArg} {r : TypeRow}
    (h : namedRow d cs = some r) : SelectorsInjective r := by
  unfold namedRow at h
  split at h <;> try split at h
  all_goals cases h <;> decide

private theorem rowOf_selectors (inv : Inventory) (t : Ty) :
    SelectorsInjective (rowOf inv t) := by
  unfold rowOf
  split <;> try decide
  split
  · rename_i r hr
    exact named_selectors hr
  · split
    · unfold classRow
      repeat' split
      all_goals decide
    · decide

private theorem primitive_not_handle (inv : Inventory) (t : Ty) (hp : rowPrimitive t = true) :
    rowHandle inv t = false := by
  unfold rowHandle rowOf
  split <;> try rfl
  all_goals simp_all [rowPrimitive]

private theorem slotCell_injective (slots : SlotMapInjective) (r : TypeRow) (h c n : Nat)
    (hn : n ≤ c) : SlotsInjective ((slotCell r).slot h c) n := by
  simp only [slotCell]
  split
  · intro i k hi hk
    exact slots (some h) c n (by omega) hn i k hi hk
  · intro i k _ _ he
    exact he

private theorem slotCell_lt (r : TypeRow) (h c i : Nat) (hi : i < c) :
    (slotCell r).slot h c i < c := by
  simp only [slotCell]
  split
  · exact (slotOf_lt (some h) c i hi).2
  · exact (slotOf_lt none c i hi).1

/-- Clearing a part after replacing it hides the entire change. Both
clears succeed, so neither metadata read falls back to the original value. -/
private theorem clear_after_set {ps ps' : Parts} {i : Nat} {x : Owned}
    (h : ps.set? i (some x) = some ps') :
    ∃ q, ps.set? i none = some q ∧ ps'.set? i none = some q := by
  induction i generalizing ps ps' with
  | zero =>
    cases ps <;> simp [Parts.set?] at h
    all_goals
      subst ps'
      exact ⟨_, rfl, rfl⟩
  | succ i ih =>
    cases ps with
    | nil => cases h
    | vacant r | full _ r =>
      simp only [Parts.set?, Option.map_eq_some_iff] at h
      obtain ⟨r', hr, rfl⟩ := h
      obtain ⟨q, hq, hq'⟩ := ih hr
      simp only [Parts.set?, hq, hq', Option.map_some]
      exact ⟨_, rfl, rfl⟩

/-- Reading the element total needs a populated count word and an integer
capacity word, even on values for which no shape premise is available. -/
private theorem storedTotal_parts (heap : Bool) (tag : Nat) (ps : Parts) :
    storedTotal (.agg heap tag ps) =
      match ps.get? Layout.len, ps.get? Layout.cap with
      | some (some _), some (some (.int _ _ n)) => some n.toNat
      | _, _ => none := by
  cases ps with
  | full _ tail =>
    cases tail with
    | full x _ => cases x <;> rfl
    | _ => rfl
  | _ => rfl

private theorem checkedExtent_setAt_slots (lengths : Owned → Option (List Nat))
    {v v' : Owned} {j : Nat} {path : Path} {w : Option Owned}
    (edit : v.setAt (Layout.slots :: j :: path) w = some v') (i : Nat) :
    checkedExtent lengths v i = checkedExtent lengths v' i := by
  cases v with
  | agg heap tag ps =>
    simp only [Owned.setAt] at edit
    split at edit <;> try contradiction
    split at edit <;> try contradiction
    split at edit <;> try contradiction
    obtain ⟨ps', put, rfl⟩ := Option.map_eq_some_iff.mp edit
    have metadata_eq : segmentMetadata (.agg heap tag ps) = segmentMetadata (.agg heap tag ps') := by
      obtain ⟨q, hq, hq'⟩ := clear_after_set put
      simp [segmentMetadata, Owned.setAt, hq, hq']
    have total : storedTotal (.agg heap tag ps) = storedTotal (.agg heap tag ps') := by
      rw [storedTotal_parts, storedTotal_parts,
        WinFacts.get?_set?_ne ps Layout.slots _ ps' Layout.len put (by decide),
        WinFacts.get?_set?_ne ps Layout.slots _ ps' Layout.cap put (by decide)]
    simp only [checkedExtent, metadata_eq, total]
  | _ => simp [Owned.setAt] at edit

end L3

open L3 in
/-- The projections of TYPE-1 and TYPE-12 supply the cell laws of chapter 7. -/
theorem rowCellsLawful_of_bounds (slots : SlotMapInjective) (bounds : ExtentBounds) :
    RowCellsLawful := by
  intro inv page lengths rest
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _ h c n hn
    exact slotCell_injective slots (rowOf inv t) h c n hn
  · intro t _ h c i hi
    exact slotCell_lt (rowOf inv t) h c i hi
  · intro t hr
    apply (rowOf_selectors inv t).1
    intro ho
    apply hr
    change rowRange inv t = none
    simp [rowRange, ho]
  · intro t hp
    apply (rowOf_selectors inv t).2.1
    change 0 < (if (rowOf inv t).subscript.contains .page then page t else 0) at hp
    split at hp
    · assumption
    · exact absurd hp (Nat.lt_irrefl 0)
  · intro t hs
    refine ⟨(rowOf_selectors inv t).2.2 hs, ?_, ?_⟩
    · intro v i a b _ he
      exact bounds lengths v i a b he
    · intro v v' j path w edit i
      exact checkedExtent_setAt_slots lengths edit i
  · intro t hp
    exact primitive_not_handle inv t hp

end Kernel
