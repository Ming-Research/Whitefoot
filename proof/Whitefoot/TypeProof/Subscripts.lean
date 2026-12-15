import Whitefoot.TypeProof.Interface

/-!
# Part L3, piece 19 (#1067): subscript, range and page position maps

The proofs of `SlotMapInjective`, `OffsetsContiguous`, `PageMapInjective`
and `ExtentBounds`, each a theorem of namespace `Kernel` whose type is the
statement, listed in `Whitefoot/theorems.txt` under this file. They are
facts of the position maps of TYPE-12's Subscript column and of the segment
extent `L3.checkedExtent` computes, and take no other piece's statement as
a premise.
-/

namespace Kernel

/-- A window of capacity `cap` sends two offsets below a length of at most
`cap` to one slot `(head + i) mod cap` only when they are equal. -/
theorem slotMapInjective : SlotMapInjective := by
  unfold SlotMapInjective SlotsInjective
  intro head cap len _ hlen i j hi hj heq
  simp only [slotOf] at heq
  have e1 := Nat.div_add_mod (head.getD 0 + i) cap
  have e2 := Nat.div_add_mod (head.getD 0 + j) cap
  rw [heq] at e1
  rcases Nat.lt_trichotomy ((head.getD 0 + i) / cap) ((head.getD 0 + j) / cap) with hq | hq | hq
  · have hm : cap * ((head.getD 0 + i) / cap + 1) ≤ cap * ((head.getD 0 + j) / cap) :=
      Nat.mul_le_mul_left cap hq
    rw [Nat.left_distrib, Nat.mul_one] at hm
    omega
  · rw [hq] at e1
    omega
  · have hm : cap * ((head.getD 0 + j) / cap + 1) ≤ cap * ((head.getD 0 + i) / cap) :=
      Nat.mul_le_mul_left cap hq
    rw [Nat.left_distrib, Nat.mul_one] at hm
    omega

/-- A contiguous base selects slot `i` and a reference's run slot
`start + i`, so consecutive offsets select adjacent slots. -/
theorem offsetsContiguous : OffsetsContiguous := by
  unfold OffsetsContiguous SlotsContiguous
  intro len
  refine ⟨fun i _ => rfl, fun start i _ => ?_⟩
  show start + (i + 1) = start + i + 1
  omega

/-- An offset is its page's index times the page length plus its place in
the page, so equal pairs give equal offsets. -/
theorem pageMapInjective : PageMapInjective := by
  unfold PageMapInjective
  intro b i j _ h
  simp only [pageOf, Prod.mk.injEq] at h
  obtain ⟨hd, hm⟩ := h
  have e1 := Nat.div_add_mod i b
  have e2 := Nat.div_add_mod j b
  rw [hd, hm] at e1
  omega

/-- The extent of a segment lies within the sum of the lengths. -/
theorem L3.extent_bounds :
    ∀ (ns : List Nat) (i a b : Nat), L3.extent ns i = some (a, b) → a ≤ b ∧ b ≤ ns.sum
  | [], _, _, _, h => by simp [L3.extent] at h
  | n :: ns, 0, a, b, h => by
    simp only [L3.extent, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨Nat.zero_le _, ?_⟩
    rw [List.sum_cons]
    omega
  | n :: ns, i + 1, a, b, h => by
    simp only [L3.extent] at h
    obtain ⟨⟨a', b'⟩, hx, he⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨h1, h2⟩ := L3.extent_bounds ns i a' b' hx
    rw [List.sum_cons]
    exact ⟨by omega, by omega⟩

/-- A checked extent is read only when the lengths sum to the stored
element count, so it lies within that count. -/
theorem extentBounds : ExtentBounds := by
  unfold ExtentBounds
  intro lengths v i a b h
  unfold L3.checkedExtent at h
  cases hns : lengths (L3.segmentMetadata v) with
  | none =>
    rw [hns] at h
    have h' : (none : Option (Nat × Nat)) = some (a, b) := h
    cases h'
  | some ns =>
    cases hn : storedTotal v with
    | none =>
      rw [hns, hn] at h
      have h' : (none : Option (Nat × Nat)) = some (a, b) := h
      cases h'
    | some n =>
      rw [hns, hn] at h
      have h' : (if ns.sum == n then L3.extent ns i else none) = some (a, b) := h
      split at h'
      · rename_i hs
        have hs' : ns.sum = n := by simpa using hs
        obtain ⟨h1, h2⟩ := L3.extent_bounds ns i a b h'
        exact ⟨n, rfl, h1, by omega⟩
      · cases h'

/-- Removing the first length shifts all later boundaries by the same
amount, including the boundaries of empty segments. -/
theorem L3.extent_ordered :
    ∀ (ns : List Nat) (i j a b a' b' : Nat), i < j →
      L3.extent ns i = some (a, b) → L3.extent ns j = some (a', b') → b ≤ a'
  | [], _, _, _, _, _, _, _, hi, _ => by cases hi
  | _ :: _, _, 0, _, _, _, _, lt, _, _ => by omega
  | n :: ns, i, j + 1, a, b, a', b', lt, hi, hj => by
    rw [L3.extent] at hj
    obtain ⟨⟨c, d⟩, hj, eq⟩ := Option.map_eq_some_iff.mp hj
    simp only [Prod.mk.injEq] at eq
    cases i with
    | zero =>
      simp only [L3.extent, Option.some.injEq, Prod.mk.injEq] at hi
      omega
    | succ i =>
      rw [L3.extent] at hi
      obtain ⟨⟨u, v⟩, hi, eq'⟩ := Option.map_eq_some_iff.mp hi
      simp only [Prod.mk.injEq] at eq'
      have := L3.extent_ordered ns i j u v c d (by omega) hi hj
      omega

/-- Both indices read the same metadata and the same element total. -/
theorem L3.checkedExtent_ordered (lengths : Owned → Option (List Nat)) :
    OrderedExtents (L3.checkedExtent lengths) := by
  intro v i j a b a' b' lt hi hj
  cases hs : lengths (L3.segmentMetadata v) with
  | none => simp [L3.checkedExtent, hs] at hi
  | some ns =>
    cases ht : storedTotal v with
    | none => simp [L3.checkedExtent, hs, ht] at hi
    | some n =>
      by_cases eq : ns.sum = n
      · simp [L3.checkedExtent, hs, ht, eq] at hi hj
        exact L3.extent_ordered ns i j a b a' b' lt hi hj
      · simp [L3.checkedExtent, hs, ht, eq] at hi

theorem L3.rowCells_ordered (inv : Inventory) (page : Ty → Nat) (lengths : Owned → Option (List Nat))
    (rest : TypeCells Ty) (t : Ty) : OrderedExtents ((L3.rowCells inv page lengths rest).segmentExtent t) :=
  L3.checkedExtent_ordered lengths

theorem L3.actualCells_ordered (inv : Inventory) (lengths : Owned → Option (List Nat)) (t : Ty) :
    OrderedExtents ((L3.actualCells inv lengths).segmentExtent t) :=
  L3.checkedExtent_ordered lengths

end Kernel
