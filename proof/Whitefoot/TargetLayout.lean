module

public import Whitefoot.Layout

/-!
# Target layout (STOR-6)

What target qualification establishes and what it gives. The selected
target is a pair of bounds (`Target`); the qualification checks each element
layout against its language ceilings and the target (`Element.Qualified`),
and each runtime size is computed with checked arithmetic (`cellSize`).
Four statements follow, each for every count and index: every address a
bounds judgment admits is computed in the target's address words with no
wrap and lies inside its allocation, for contiguous storage, for storage in
pages and for segmented storage, and a size the target cannot allocate is
heap exhaustion.

The compiler that computes these layouts and stops where it cannot qualify
one is in the trusted base [SCOPE-3]. The machine of the model holds no
address and no layout, so nothing here is a step of an execution but the
stop a size gives (`sizeRequest`).
-/

@[expose] public section


namespace Kernel

-- spec STOR-6 3a70bf4803bf7ca2
/-- What the rest reads of the selected target and its ABI: the greatest
offset its address computations represent, and the byte maximum of one
runtime allocation. The compiler executable and its options fix it; no
source declaration names it. -/
structure Target where
  addressMax : Nat
  allocMax : Nat

/-- The target addresses every byte of an allocation it permits. -/
def Target.Formed (t : Target) : Prop := t.allocMax ≤ t.addressMax

/-- A value in the target's address words, which hold it modulo their size. -/
def Target.word (t : Target) (n : Nat) : Nat := n % (t.addressMax + 1)

/-- The index an address computation uses for logical index `i`: at a stride
of zero every element has the base's address and the computation uses index
zero, since a stride of zero bounds no index by its allocation
(`zeroStride_wraps`). Bounds, lengths and observations keep the logical
index. -/
def addressIndex (i stride : Nat) : Nat := if stride = 0 then 0 else i

/-- The address computation the lowering emits, each operation in the
target's words: a base offset plus an index times a stride. -/
def Target.scaled (t : Target) (base i stride : Nat) : Nat :=
  t.word (t.word base + t.word (t.word (addressIndex i stride) * t.word stride))

/-- The actual layout of a stored type under the target's ABI. -/
structure Element where
  size : Nat
  align : Nat
  stride : Nat

-- spec STOR-6 0f4219c6eb344780
-- spec STOR-6 a44b2a7776e3999d
/-- An element layout is qualified against the pair its Layout ceiling cell
gives [OP-9]: its size, alignment and stride do not exceed the three
ceilings, and its stride keeps the elements apart and aligned. An element of
no bytes may have a stride of zero. -/
structure Element.Qualified (e : Element) (ceiling : Nat × Nat) : Prop where
  size : e.size ≤ ceiling.1
  align : e.align ≤ ceiling.2
  stride : e.stride ≤ strideCeiling ceiling
  apart : e.size ≤ e.stride
  aligned : e.align ∣ e.stride

-- spec STOR-6 57d65716a2a200e2
/-- The byte size of an allocation of a padded descriptor of `header` bytes
and `count` elements of stride `stride`, compared with the target's maximum
before any allocator call. -/
def cellSize (t : Target) (header count stride : Nat) : SizeOutcome :=
  match allocSize t.allocMax count stride with
  | .size body => if header + body ≤ t.allocMax then .size (header + body) else .exhausted
  | .exhausted => .exhausted

/-- The boundaries and the padding before a segmented block's elements: one
boundary more than there are segments, rounded up to the elements'
alignment. -/
def segmentOffset (header boundary align segments : Nat) : Nat :=
  roundUp (header + (segments + 1) * boundary) align

/-- The bytes of a segmented block, from the number of its lengths and their
sum. -/
def segmentBlock (header boundary : Nat) (e : Element) (segments total : Nat) : Nat :=
  segmentOffset header boundary e.align segments + total * e.stride

/-- Address `at_` is what the target computes for offset `exact`: the exact
offset, of `size` bytes inside an allocation of `bytes`. -/
def AddressIn (t : Target) (at_ exact size bytes : Nat) : Prop :=
  at_ = exact ∧ exact + size ≤ bytes ∧ bytes ≤ t.addressMax

-- spec STOR-6 fcd60dbdfa476907
-- spec STOR-6 99f50e8a943501aa
-- spec STOR-6 2e522e072c459a60
-- spec STOR-6 272184131e52ed65
/-- [STOR-6], contiguous storage: where the size of an allocation is
computed, it is exact, fits the target's maximum and is what the allocator
receives, and for every index below the count, which OP-4's judgment proves,
the index the address uses is exact in the target's words, as is the scaled
offset, with no wrap; the
element is aligned and lies inside the allocation. -/
def ContiguousAddressesExact : Prop :=
  ∀ (t : Target) (e : Element) (ceiling : Nat × Nat) (header count bytes : Nat),
    t.Formed → e.Qualified ceiling → e.align ∣ header →
    cellSize t header count e.stride = .size bytes →
    bytes = header + count * e.stride ∧ bytes ≤ t.allocMax ∧ t.word bytes = bytes ∧
      ∀ i < count, t.word (addressIndex i e.stride) = addressIndex i e.stride ∧
        t.word (i * e.stride) = i * e.stride ∧
        e.align ∣ header + i * e.stride ∧
        AddressIn t (t.scaled header i e.stride) (header + i * e.stride) e.size bytes

-- spec STOR-6 7df7f2cfcf8c313e
-- spec STOR-6 2d6d42abdfa92b56
/-- [STOR-6], storage in pages: the cell holds a header and a directory of
`capacity` entries of stride `entry`, and each page is an allocation of its
own at its allocated length. For an element at logical index `i` whose page
is in the directory and whose place is within that page's length, the
directory index, the place in the page and both scaled offsets are exact,
each inside the allocation it addresses. The logical count is the size of no
allocation. -/
def PagedAddressesExact : Prop :=
  ∀ (t : Target) (e : Element) (ceiling : Nat × Nat)
    (header capacity entry pageHeader pageLength cell : Nat) (lengths pages : Nat → Nat) (i : Nat),
    t.Formed → e.Qualified ceiling →
    cellSize t header capacity entry = .size cell →
    (∀ k < capacity, cellSize t pageHeader (lengths k) e.stride = .size (pages k)) →
    i / pageLength < capacity → i % pageLength < lengths (i / pageLength) →
    AddressIn t (t.scaled header (i / pageLength) entry) (header + i / pageLength * entry) entry cell ∧
      AddressIn t (t.scaled pageHeader (i % pageLength) e.stride)
        (pageHeader + i % pageLength * e.stride) e.size (pages (i / pageLength))

/-- [STOR-6], segmented storage: where the block's size is computed from its
lengths [OP-9], each of its boundaries and each element of its segments is
addressed exactly inside the block. -/
def SegmentedAddressesExact : Prop :=
  ∀ (t : Target) (e : Element) (ceiling : Nat × Nat) (header boundary bytes : Nat) (lengths : List Nat),
    t.Formed → e.Qualified ceiling → 0 < e.align →
    segmentsSize t.allocMax (segmentBlock header boundary e) lengths = .size bytes →
    t.word bytes = bytes ∧
    (∀ j ≤ lengths.length,
      AddressIn t (t.scaled header j boundary) (header + j * boundary) boundary bytes) ∧
    ∀ i < lengths.foldl (· + ·) 0,
      AddressIn t (t.scaled (segmentOffset header boundary e.align lengths.length) i e.stride)
        (segmentOffset header boundary e.align lengths.length + i * e.stride) e.size bytes

/-- [STOR-6, STOR-8]: a size above the target's maximum is heap exhaustion,
whatever the trusted base's heap could serve, and no smaller allocation takes
its place; every other size is given exactly. -/
def OversizeIsExhaustion : Prop :=
  ∀ (t : Target) (header count stride : Nat) (exhaust : Exhaust) (strand : StrandId) (steps : Nat),
    (t.allocMax < header + count * stride →
      sizeRequest exhaust strand steps (cellSize t header count stride) = true) ∧
    (header + count * stride ≤ t.allocMax →
      cellSize t header count stride = .size (header + count * stride))

/-! ## Proofs -/

theorem Target.word_exact {t : Target} {n : Nat} (h : n ≤ t.addressMax) : t.word n = n :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

theorem cellSize_size {t : Target} {header count stride bytes : Nat}
    (h : cellSize t header count stride = .size bytes) :
    bytes = header + count * stride ∧ bytes ≤ t.allocMax := by
  unfold cellSize allocSize at h
  by_cases body : count * stride ≤ t.allocMax
  · rw [ite_eq_left body] at h
    simp only at h
    by_cases whole : header + count * stride ≤ t.allocMax
    · rw [ite_eq_left whole] at h
      cases h
      exact ⟨rfl, whole⟩
    · rw [ite_eq_right whole] at h
      cases h
  · rw [ite_eq_right body] at h
    cases h

/-- The element at an index below the count ends within the elements. -/
theorem element_ends {i count size stride : Nat} (h : i < count) (apart : size ≤ stride) :
    i * stride + size ≤ count * stride := by
  have next : (i + 1) * stride ≤ count * stride := Nat.mul_le_mul_right stride h
  rw [Nat.succ_mul] at next
  omega

/-- Every scaled offset of an index below the count, at a stride that keeps
the elements apart, in an allocation that holds the elements, is computed
exactly. -/
theorem indexed_exact {t : Target} {base i count stride size bytes : Nat}
    (apart : size ≤ stride) (h : i < count) (holds : base + count * stride ≤ bytes)
    (fits : bytes ≤ t.addressMax) :
    t.word (addressIndex i stride) = addressIndex i stride ∧ t.word (i * stride) = i * stride ∧
      AddressIn t (t.scaled base i stride) (base + i * stride) size bytes := by
  have ends := element_ends h apart
  have scaled : addressIndex i stride * stride = i * stride := by
    unfold addressIndex
    split
    · rename_i zero
      rw [zero, Nat.mul_zero, Nat.mul_zero]
    · rfl
  have index : addressIndex i stride ≤ i * stride := by
    unfold addressIndex
    split
    · exact Nat.zero_le _
    · rename_i some_
      exact Nat.le_mul_of_pos_right i (Nat.pos_of_ne_zero some_)
  have one : 1 * stride ≤ count * stride := Nat.mul_le_mul_right stride (by omega)
  have hi : t.word (addressIndex i stride) = addressIndex i stride := Target.word_exact (by omega)
  have hs : t.word stride = stride := Target.word_exact (by omega)
  have hm : t.word (i * stride) = i * stride := Target.word_exact (by omega)
  have hb : t.word base = base := Target.word_exact (by omega)
  refine ⟨hi, hm, ?_, by omega, fits⟩
  unfold Target.scaled
  rw [hi, hs, scaled, hm, hb]
  exact Target.word_exact (by omega)

theorem contiguousAddressesExact : ContiguousAddressesExact := by
  intro t e ceiling header count bytes formed q aligned h
  obtain ⟨exact_, fits⟩ := cellSize_size h
  have formed : t.allocMax ≤ t.addressMax := formed
  refine ⟨exact_, fits, Target.word_exact (by omega), fun i hi => ?_⟩
  obtain ⟨a, b, c⟩ := indexed_exact (t := t) (base := header) q.apart hi
    (Nat.le_of_eq exact_.symm) (Nat.le_trans fits formed)
  exact ⟨a, b, Nat.dvd_add aligned (Nat.dvd_trans q.aligned (Nat.dvd_mul_left e.stride i)), c⟩

theorem pagedAddressesExact : PagedAddressesExact := by
  intro t e ceiling header capacity entry pageHeader pageLength cell lengths pages i formed q hcell hpages
    inDirectory inPage
  have formed : t.allocMax ≤ t.addressMax := formed
  obtain ⟨cellExact, cellFits⟩ := cellSize_size hcell
  obtain ⟨pageExact, pageFits⟩ := cellSize_size (hpages _ inDirectory)
  exact ⟨(indexed_exact (Nat.le_refl entry) inDirectory (Nat.le_of_eq cellExact.symm)
      (Nat.le_trans cellFits formed)).2.2,
    (indexed_exact q.apart inPage (Nat.le_of_eq pageExact.symm)
      (Nat.le_trans pageFits formed)).2.2⟩

theorem le_roundUp {x a : Nat} (h : 0 < a) : x ≤ roundUp x a := by
  unfold roundUp
  rw [ite_eq_right (by omega)]
  have whole := Nat.div_add_mod (x + a - 1) a
  have rest := Nat.mod_lt (x + a - 1) h
  rw [Nat.mul_comm] at whole
  omega

theorem segmentedAddressesExact : SegmentedAddressesExact := by
  intro t e ceiling header boundary bytes lengths formed q alignPositive h
  have formed : t.allocMax ≤ t.addressMax := formed
  have sized : bytes = segmentBlock header boundary e lengths.length (lengths.foldl (· + ·) 0) ∧
      bytes ≤ t.allocMax := by
    unfold segmentsSize at h
    simp only at h
    split at h
    · split at h
      · rename_i fits
        cases h
        exact ⟨rfl, fits⟩
      · cases h
    · cases h
  obtain ⟨exact_, fits⟩ := sized
  unfold segmentBlock at exact_
  have before : header + (lengths.length + 1) * boundary ≤
      segmentOffset header boundary e.align lengths.length := le_roundUp alignPositive
  refine ⟨Target.word_exact (by omega), fun j hj => ?_, fun i hi => ?_⟩
  · exact (indexed_exact (count := lengths.length + 1) (Nat.le_refl boundary)
      (Nat.lt_succ_of_le hj) (by omega) (Nat.le_trans fits formed)).2.2
  · exact (indexed_exact q.apart hi (Nat.le_of_eq exact_.symm) (Nat.le_trans fits formed)).2.2

theorem oversizeIsExhaustion : OversizeIsExhaustion := by
  intro t header count stride exhaust strand steps
  constructor
  · intro over
    have : cellSize t header count stride = .exhausted := by
      unfold cellSize allocSize
      split
      · rename_i body eq
        split at eq
        · cases eq
          rw [ite_eq_right (by omega)]
        · cases eq
      · rfl
    rw [this]
    rfl
  · intro fits
    unfold cellSize allocSize
    rw [ite_eq_left (by omega)]
    simp only
    rw [ite_eq_left fits]

/-- With a stride of zero the size of an allocation bounds no index: a count
the target allocates has an index its address words do not represent. -/
theorem zeroStride_wraps :
    ∃ (t : Target) (count i : Nat), t.Formed ∧ cellSize t 0 count 0 = .size 0 ∧ i < count ∧ t.word i ≠ i :=
  ⟨{ addressMax := 7, allocMax := 7 }, 9, 8, by unfold Target.Formed; decide, by decide, by decide, by decide⟩

end Kernel
