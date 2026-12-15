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

end Kernel
