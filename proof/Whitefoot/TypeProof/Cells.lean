import Whitefoot.TypeProof.Storage
import Whitefoot.StatementsL3
import Whitefoot.OpProof.WindowFacts

/-! # Ownership's premises on the type property table

`rowCellsLawful_of_bounds` derives `LawfulCells` from the rows, using
`SlotMapInjective` for ring offsets and `ExtentBounds` for segment ends.
The shared list of segment lengths gives ordered extents directly.
The other cells and the reader of segment lengths are arbitrary.
-/

namespace Kernel
namespace L3

/-- Rows that offer a range, page or segment, and a window's row, mark the slot
map injective, and no window's row gives a segment offset. -/
private abbrev SelectorsInjective (r : TypeRow) : Prop :=
  (r.origin ≠ .noOrigin → (slotCell r).injective = true) ∧
  (r.subscript.contains .page = true → (slotCell r).injective = true) ∧
  (r.subscript.contains .segmentOffset = true → (slotCell r).injective = true) ∧
  (rowWindow r = true → (slotCell r).injective = true ∧ r.subscript.contains .segmentOffset = false)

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

/-- An enum's row ends no handle and measures no bytes. -/
private abbrev PayloadRow (r : TypeRow) : Prop :=
  r.parts = .payloadFieldsOwned → (r.release == .handle) = false ∧ r.measures.contains .bytesBounded = false

private theorem named_payload {d : DeclId} {cs : List CArg} {r : TypeRow}
    (h : namedRow d cs = some r) : PayloadRow r := by
  unfold namedRow at h
  split at h <;> try split at h
  all_goals cases h <;> decide

private theorem rowOf_payload (inv : Inventory) (t : Ty) : PayloadRow (rowOf inv t) := by
  unfold rowOf
  split <;> try decide
  split
  · rename_i r hr
    exact named_payload hr
  · split
    · unfold classRow
      repeat' split
      all_goals decide
    · decide

theorem payload_not_handle (inv : Inventory) (t : Ty) (h : (rowOf inv t).parts = .payloadFieldsOwned) :
    rowHandle inv t = false :=
  (rowOf_payload inv t h).1

/-- An enum's row frees nothing of its own. -/
private abbrev PayloadParts (r : TypeRow) : Prop := r.parts = .payloadFieldsOwned → r.release = .parts

private theorem named_payload_parts {d : DeclId} {cs : List CArg} {r : TypeRow}
    (h : namedRow d cs = some r) : PayloadParts r := by
  unfold namedRow at h
  split at h <;> try split at h
  all_goals cases h <;> decide

private theorem rowOf_payload_parts (inv : Inventory) (t : Ty) : PayloadParts (rowOf inv t) := by
  unfold rowOf
  split <;> try decide
  split
  · rename_i r hr
    exact named_payload_parts hr
  · split
    · unfold classRow
      repeat' split
      all_goals decide
    · decide

theorem payload_no_release (inv : Inventory) (t : Ty) (h : (rowOf inv t).parts = .payloadFieldsOwned) :
    releaseAction inv [] t = false := by
  unfold releaseAction
  rw [rowOf_payload_parts inv t h]

theorem primitive_not_handle (inv : Inventory) (t : Ty) (hp : rowPrimitive inv t = true) :
    rowHandle inv t = false := by
  cases t with
  | int | float | unit =>
    unfold rowHandle rowOf
    split <;> first | rfl | simp_all
  | _ =>
    simp only [rowPrimitive, Bool.and_eq_true, beq_iff_eq] at hp
    exact payload_not_handle inv _ hp.1

private theorem primitive_not_keySet (inv : Inventory) (t : Ty) (hp : rowPrimitive inv t = true) :
    (rowOf inv t).measures.contains .bytesBounded = false := by
  cases t with
  | int | float | unit =>
    unfold rowOf
    split <;> first | rfl | simp_all
  | _ =>
    simp only [rowPrimitive, Bool.and_eq_true, beq_iff_eq] at hp
    exact (rowOf_payload inv _ hp.1).2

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
  | keyed s =>
    have hs : ∃ t, v' = .keyed t := by
      simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at edit
      split at edit <;> try contradiction
      split at edit <;> try contradiction
      obtain ⟨t, eq, _⟩ := Sparse.set_spec edit
      exact ⟨_, eq⟩
    obtain ⟨t, rfl⟩ := hs
    simp [checkedExtent, storedTotal]
  | _ => simp [Owned.setAt] at edit

/-- Removing the first length shifts all later boundaries by the same
amount, including the boundaries of empty segments. -/
theorem extent_ordered :
    ∀ (ns : List Nat) (i j a b a' b' : Nat), i < j →
      extent ns i = some (a, b) → extent ns j = some (a', b') → b ≤ a'
  | [], _, _, _, _, _, _, _, hi, _ => by cases hi
  | _ :: _, _, 0, _, _, _, _, lt, _, _ => by omega
  | n :: ns, i, j + 1, a, b, a', b', lt, hi, hj => by
    rw [extent] at hj
    obtain ⟨⟨c, d⟩, hj, eq⟩ := Option.map_eq_some_iff.mp hj
    simp only [Prod.mk.injEq] at eq
    cases i with
    | zero =>
      simp only [extent, Option.some.injEq, Prod.mk.injEq] at hi
      omega
    | succ i =>
      rw [extent] at hi
      obtain ⟨⟨u, v⟩, hi, eq'⟩ := Option.map_eq_some_iff.mp hi
      simp only [Prod.mk.injEq] at eq'
      have := extent_ordered ns i j u v c d (by omega) hi hj
      omega

/-- Both indices read the same metadata and the same element total. -/
theorem checkedExtent_ordered (lengths : Owned → Option (List Nat)) :
    OrderedExtents (checkedExtent lengths) := by
  intro v i j a b a' b' lt hi hj
  cases hs : lengths (segmentMetadata v) with
  | none => simp [checkedExtent, hs] at hi
  | some ns =>
    cases ht : storedTotal v with
    | none => simp [checkedExtent, hs, ht] at hi
    | some n =>
      by_cases eq : ns.sum = n
      · simp [checkedExtent, hs, ht, eq] at hi hj
        exact extent_ordered ns i j a b a' b' lt hi hj
      · simp [checkedExtent, hs, ht, eq] at hi

theorem rowCells_ordered (inv : Inventory) (page : Ty → Nat) (lengths : Owned → Option (List Nat))
    (rest : TypeCells Ty) (t : Ty) : OrderedExtents ((rowCells inv page lengths rest).segmentExtent t) :=
  checkedExtent_ordered lengths

theorem actualCells_ordered (inv : Inventory) (lengths : Owned → Option (List Nat)) (t : Ty) :
    OrderedExtents ((actualCells inv lengths).segmentExtent t) :=
  checkedExtent_ordered lengths

end L3

open L3 in
/-- The projections of TYPE-1 and TYPE-12 supply the cell laws of chapter 7. -/
theorem rowCellsLawful_of_bounds (slots : SlotMapInjective) (bounds : ExtentBounds) :
    RowCellsLawful := by
  intro inv page lengths rest
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl,
    fun t ht => (rowOf_selectors inv t).2.2.2 ht, fun _ => rfl⟩
  · intro t _ h c n hn
    exact slotCell_injective slots (rowOf inv t) h c n hn
  · intro t _ h c
    exact ⟨slotCell_lt (rowOf inv t) h c, slotCell_injective slots (rowOf inv t) h c c (Nat.le_refl c)⟩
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
    refine ⟨(rowOf_selectors inv t).2.2.1 hs, ?_, ?_, rowCells_ordered inv page lengths rest t⟩
    · intro v i a b _ he
      exact bounds lengths v i a b he
    · intro v v' j path w edit i
      exact checkedExtent_setAt_slots lengths edit i
  · intro t hp
    exact ⟨primitive_not_handle inv t hp, primitive_not_keySet inv t hp⟩

end Kernel
