module

public import Whitefoot.OpProof.Common

/-!
# The proofs of part L5: windows and pages

The file of item 862, which proves `PagedReplacementCopiesBounded`,
`PageLengthBound`, `SubscriptInBoundsSelectsFilled`, `WindowMeasuresBounded`,
`EntryOffsetsInjective`, `LayoutMeasuresAgree`,
`ClearReleasesInOrder` and `FreeEmptyReleasesNoElement` outright, taking no
other piece's statement as a premise
(`research/investigations/spec-redesign/LEAN-L5.md`, "The pieces of the
proofs").
-/

@[expose] public section


namespace Kernel

/-! ## Paged growth and the page length -/

theorem pagedReplacementCopiesBounded : PagedReplacementCopiesBounded := by
  intro b len cap cap' _
  unfold pagedGrowthCopies
  split
  · split
    · rename_i h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [Nat.min_def]
      split <;> split <;> omega
    · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- The doubling loop of `pageLength` stops at a length whose product with the
stride is at most 4096 and whose double's is above it, when it starts below
4096 and has steps enough to pass it. -/
theorem pageLength_go (stride : Nat) :
    ∀ (n b : Nat), b * stride ≤ 4096 → 4096 < 2 ^ n * (b * stride) →
      pageLength.go stride n b * stride ≤ 4096 ∧ 4096 < 2 * (pageLength.go stride n b * stride)
  | 0, b, h1, h2 => by
    simp only [Nat.pow_zero, Nat.one_mul] at h2
    omega
  | n + 1, b, h1, h2 => by
    simp only [pageLength.go]
    by_cases h : 2 * b * stride ≤ 4096
    · simp only [h, ↓reduceIte]
      apply pageLength_go stride n (2 * b) h
      have e : 2 ^ (n + 1) * (b * stride) = 2 ^ n * (2 * b * stride) := by
        rw [Nat.pow_succ]
        first
          | ac_rfl
          | simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      omega
    · simp only [h, ↓reduceIte]
      have e : 2 * b * stride = 2 * (b * stride) := Nat.mul_assoc 2 b stride
      omega

theorem pageLengthBound : PageLengthBound := by
  intro stride h0 h1
  have hz : ¬ ((stride == 0 || 4096 < stride) = true) := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  unfold pageLength
  first
    | rw [ite_eq_right hz]
    | simp only [hz, ↓reduceIte]
  have h13 : 4096 < 2 ^ 13 * (1 * stride) := by
    rw [Nat.one_mul, show (2 : Nat) ^ 13 = 8192 from rfl]
    omega
  obtain ⟨hle, hlt⟩ := pageLength_go stride 13 1 (by omega) h13
  refine ⟨hle, ?_⟩
  rw [Nat.mul_assoc]
  exact hlt

/-! ## A window's view -/

/-- A well-formed window's length is at most its capacity, and its head is
zero or below the capacity (WIN-1). -/
theorem view_bounds {L : WindowLayout} {w : Owned} {v : View} (hv : L.view w = some v) :
    v.len ≤ v.cap ∧ (v.head = 0 ∨ v.head < v.cap) := by
  -- The test `view` makes once its measures and slots are read, over any
  -- elements `E` and filled count `F`.
  have key : ∀ (n c h : Nat) (ss : List (Option Owned)) (E : List Owned) (F : Nat),
      (if (decide (n ≤ c) && ss.length == c && (h == 0 || decide (h < c))) = true then
        (if (E.length == n && F == n) = true then some ({ elems := E, cap := c, head := h } : View)
        else none)
      else none) = some v →
      v.len ≤ v.cap ∧ (v.head = 0 ∨ v.head < v.cap) := by
    intro n c h ss E F hv
    split at hv
    · rename_i hc
      split at hv
      · rename_i he
        simp only [Option.some.injEq] at hv
        subst hv
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true] at hc he
        simp only [View.len]
        omega
      · simp at hv
    · simp at hv
  unfold WindowLayout.view at hv
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
  obtain ⟨n, -, c, -, hv⟩ := hv
  -- `view` reads the head and the slots by a match each, the rest of its
  -- block in each arm.
  split at hv
  all_goals
    rw [Option.bind_eq_some_iff] at hv
    obtain ⟨h, -, hv⟩ := hv
    try dsimp only at hv
    split at hv
    all_goals
      rw [Option.bind_eq_some_iff] at hv
      obtain ⟨ss, -, hv⟩ := hv
      exact key n c h ss _ _ hv

/-- Slot (h + i) mod c, read back through `View.slots`' map from a slot to
its logical index, is logical index i. -/
theorem slot_index_roundtrip {c h i : Nat} (hh : h < c) (hi : i < c) :
    ((h + i) % c + c - h % max c 1) % max c 1 = i := by
  have hm : max c 1 = c := by
    first
      | exact Nat.max_eq_left (by omega)
      | simp only [Nat.max_def]; split <;> omega
  rw [hm, Nat.mod_eq_of_lt hh]
  by_cases hlt : h + i < c
  · rw [Nat.mod_eq_of_lt hlt, show h + i + c - h = i + c by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · rw [Nat.mod_eq_sub_mod (show h + i ≥ c by omega),
      Nat.mod_eq_of_lt (show h + i - c < c by omega), show h + i - c + c - h = i by omega,
      Nat.mod_eq_of_lt hi]

theorem subscriptInBoundsSelectsFilled : SubscriptInBoundsSelectsFilled := by
  intro L w v i hv hi
  obtain ⟨hlc, hhc⟩ := view_bounds hv
  have hlen : i < v.elems.length := hi
  simp only [View.len] at hlc
  have hic : i < v.cap := by omega
  have hc : 0 < v.cap := by omega
  have hh : v.head < v.cap := by omega
  have hj : (v.head + i) % v.cap < v.cap := Nat.mod_lt _ hc
  refine ⟨v.elems[i], ?_, ?_⟩
  · show v.elems[i]? = some v.elems[i]
    exact List.getElem?_eq_getElem hlen
  · unfold View.slots
    rw [List.getElem?_map]
    first
      | rw [List.getElem?_range hj]
      | simp only [List.getElem?_range, hj, ↓reduceIte]
    show v.elems[((v.head + i) % v.cap + v.cap - v.head % max v.cap 1) % max v.cap 1]? = some v.elems[i]
    rw [slot_index_roundtrip hh hic]
    exact List.getElem?_eq_getElem hlen

theorem windowMeasuresBounded : WindowMeasuresBounded := by
  intro L w v hv
  obtain ⟨hl, hh⟩ := view_bounds hv
  constructor
  · show ∀ c, some v.cap = some c → v.len ≤ c
    intro c hc
    cases hc
    exact hl
  · show ∀ c, some v.cap = some c → v.head ≤ c
    intro c hc
    cases hc
    omega

/-- The place of an entry holds the whole key, so two offsets that select one
place select one key, which stands once in the set. -/
theorem entryOffsetsInjective : EntryOffsetsInjective := by
  intro m ks valid i j p hi hj
  unfold Prelude.KeySet.valid at valid
  have distinct : ks.keys.Nodup :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp valid).1).2.2.2
  have hi' : (ks.keys.map m.entry)[i]? = some p := hi
  have hj' : (ks.keys.map m.entry)[j]? = some p := hj
  rw [List.getElem?_map] at hi' hj'
  obtain ⟨a, ha, ea⟩ := Option.map_eq_some_iff.mp hi'
  obtain ⟨b, hb, eb⟩ := Option.map_eq_some_iff.mp hj'
  have path : m.path ++ [Layout.slots, Sparse.index a] = m.path ++ [Layout.slots, Sparse.index b] :=
    congrArg Place.path (ea.trans eb.symm)
  have key : a = b :=
    Sparse.index_injective (List.cons.inj (List.cons.inj (List.append_cancel_left path)).2).1
  subst key
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp ha
  exact (List.Nodup.getElem?_inj lt distinct).mp (ha.trans hb.symm)

theorem layoutMeasuresAgree : LayoutMeasuresAgree := by
  intro L w v hv
  first
    | simp [WindowLayout.measure, hv]
    | (rw [WindowLayout.measure, WindowLayout.measure, hv]; exact ⟨rfl, rfl⟩)

/-! ## Releases -/

theorem clearReleasesInOrder : ClearReleasesInOrder := by
  intro lay t w res L v hv he
  cases hs : L.store w { v with elems := [] } with
  | none => simp [winClear, hv, hs, Option.bind_eq_bind, Option.pure_def] at he
  | some w' =>
    simp [winClear, hv, hs, Option.bind_eq_bind, Option.pure_def] at he
    subst he
    rfl

theorem freeEmptyReleasesNoElement : FreeEmptyReleasesNoElement := by
  intro lay tys vs res he
  simp only [winFreeEmpty] at he
  split at he
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨v, -, he⟩ := he
    split at he
    · simp only [Option.pure_def, Option.some.injEq] at he
      subst he
      rfl
    · cases he
  · cases he

end Kernel
