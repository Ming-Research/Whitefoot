import Whitefoot.Value

/-! # Stability of logical entry places

The gap before a cell counts default entries. Insertion splits a gap and
removal combines two gaps. Neither operation changes any other index.
-/

namespace Kernel.Sparse

theorem bytes_index : ∀ bs, bytes (index bs) = bs
  | [] => by rw [index, bytes]
  | b :: bs => by
    rw [index, show 1 + b.val + 256 * index bs = b.val + 256 * index bs + 1 by omega, bytes]
    have bound := b.isLt
    have hd : (b.val + 256 * index bs) / 256 = index bs := by omega
    rw [hd, bytes_index bs]
    exact congrArg (fun x => x :: bs) (Fin.ext (by dsimp; omega))

theorem index_injective {a b} (eq : index a = index b) : a = b := by
  rw [← bytes_index a, ← bytes_index b, eq]

theorem index_bytes (i : Nat) : index (bytes i) = i := by
  match i with
  | 0 => rw [bytes, index]
  | n + 1 =>
    rw [bytes, index, index_bytes (n / 256)]
    dsimp
    omega
termination_by i
decreasing_by omega

theorem pack_unpack (w : Option Parts) : pack (unpack w) = some w := by
  cases w with
  | none => rfl
  | some ps => cases ps <;> rfl

theorem unpack_pack {w : Option Owned} {u : Option Parts}
    (h : pack w = some u) : unpack u = w := by
  unfold pack at h
  split at h <;> cases h <;> rfl

theorem put_find : ∀ (s : Sparse) (i : Nat), s.put i (s.find? i) = s
  | .nil, _ => rfl
  | .cell k ps tail, i => by
    simp only [put, find?]
    by_cases lt : i < k
    · simp [lt]
    by_cases eq : i = k
    · simp [eq]
    simp [lt, eq, put_find tail (i - (k + 1))]

/-- Putting an entry's old payload back undoes any change of that entry,
gaps included. -/
theorem put_put : ∀ (s : Sparse) (i : Nat) (w : Option Parts), (s.put i w).put i (s.find? i) = s
  | .nil, i, w => by cases w <;> simp [put, find?, skip]
  | .cell k ps tail, i, w => by
    by_cases lt : i < k
    · cases w with
      | none => simp [put, find?, lt]
      | some qs =>
        have gap : i + 1 + (k - (i + 1)) = k := by omega
        simp [put, find?, lt, skip, gap]
    by_cases eq : i = k
    · subst i
      cases w with
      | none =>
        cases tail with
        | nil => simp [put, find?, skip]
        | cell g qs r =>
          have lt' : k < k + 1 + g := by omega
          have gap : k + 1 + g - (k + 1) = g := by omega
          simp [put, find?, skip, lt', gap]
      | some qs => simp [put, find?]
    simp [put, find?, lt, eq, put_put tail (i - (k + 1)) w]

/-- Two maps whose stored payloads agree at every key are one map: a cell
stores an entry at its key, so the cells and their gaps follow. -/
theorem find_ext : ∀ (a b : Sparse), (∀ i, a.find? i = b.find? i) → a = b
  | .nil, .nil, _ => rfl
  | .nil, .cell k _ _, h => by
    have e := h k
    simp [find?] at e
  | .cell k _ _, .nil, h => by
    have e := h k
    simp [find?] at e
  | .cell k ps t, .cell k' ps' t', h => by
    have hk : k = k' := by
      rcases Nat.lt_trichotomy k k' with lt | eq | gt
      · have e := h k
        simp [find?, lt] at e
      · exact eq
      · have e := h k'
        simp [find?, gt] at e
    subst k'
    have hp : ps = ps' := by
      have e := h k
      simpa [find?] using e
    subst ps'
    rw [find_ext t t' fun i => by
      have e := h (i + (k + 1))
      have n1 : ¬ (i + (k + 1) < k) := by omega
      have n2 : i + (k + 1) ≠ k := by omega
      simp only [find?, n1, n2, ↓reduceIte, Nat.add_sub_cancel] at e
      exact e]

/-- Maps that read alike at every key are one map. -/
theorem get_ext {s t : Sparse} (h : ∀ i, s.get i = t.get i) : s = t :=
  find_ext s t fun i => by
    have eq := congrArg pack (h i)
    simp only [get, pack_unpack] at eq
    exact Option.some.inj eq

theorem set_get (s : Sparse) (i : Nat) : s.set? i (s.get i) = some (.keyed s) := by
  simp [set?, get, pack_unpack, put_find]

private theorem find_skip (s : Sparse) (n i : Nat) :
    (skip n s).find? i = if i < n then none else s.find? (i - n) := by
  cases s with
  | nil => simp [skip, find?]
  | cell k ps tail =>
    simp only [skip, find?]
    repeat' first | rfl | omega | split | (congr 1; omega)

theorem find_put : ∀ (s : Sparse) (i j : Nat) (w : Option Parts),
    (s.put i w).find? j = if j = i then w else s.find? j
  | .nil, i, j, w => by
    cases w <;> simp only [put, find?] <;> repeat' first | rfl | omega | split
  | .cell k ps tail, i, j, w => by
    simp only [put]
    split
    · rename_i lt
      cases w with
      | none =>
        by_cases eq : j = i
        · simp [eq, find?, lt]
        · simp [eq]
      | some qs =>
        simp only [find?]
        repeat' first | rfl | omega | split | (congr 1; omega)
    · split
      · rename_i eq
        subst i
        cases w with
        | none =>
          rw [find_skip, find?]
          repeat' first | rfl | omega | split
        | some qs =>
          simp only [find?]
          repeat' first | rfl | omega | split
      · simp only [find?, find_put tail (i - (k + 1)) (j - (k + 1)) w]
        repeat' first | rfl | omega | split

theorem set_spec {s : Sparse} {i : Nat} {w : Option Owned} {v : Owned}
    (h : s.set? i w = some v) :
    ∃ s', v = .keyed s' ∧ ∀ j, s'.get j = if j = i then w else s.get j := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨_, rfl, fun j => ?_⟩
  simp only [get, find_put]
  split
  · exact unpack_pack hu
  · rfl

theorem get_mem {o : ObjId} {v : Owned} : ∀ (s : Sparse) (i : Nat),
    s.get i = some v → o ∈ v.handles → o ∈ s.handles
  | .nil, _, h, ho => by
    cases h
    exact absurd ho (by simp [Owned.handles, Parts.handles])
  | .cell k ps tail, i, h, ho => by
    simp only [get, find?] at h
    split at h
    · cases h
      exact absurd ho (by simp [Owned.handles, Parts.handles])
    split at h
    · cases ps <;> cases h <;> exact List.mem_append_left _ ho
    · exact List.mem_append_right _ (get_mem tail _ h ho)

/-- A vacant entry and an absent one both hold zero handles. -/
def count (o : ObjId) (w : Option Parts) : Nat :=
  match w with
  | none => 0
  | some ps => ps.handles.count o

theorem put_count (o : ObjId) : ∀ (s : Sparse) (i : Nat) (w : Option Parts),
    (s.put i w).handles.count o + count o (s.find? i) = s.handles.count o + count o w
  | .nil, i, w => by cases w <;> simp [put, handles, find?, count]
  | .cell k ps tail, i, w => by
    have hs : (skip (k + 1) tail).handles = tail.handles := by cases tail <;> rfl
    simp only [put, find?, handles, List.count_append]
    split
    · cases w <;> simp [handles, count, List.count_append] <;> omega
    · split
      · cases w <;> simp [handles, count, hs, List.count_append] <;> omega
      · have ih := put_count o tail (i - (k + 1)) w
        simp only [handles, List.count_append]
        omega

/-- Installing a value never introduces a handle from outside the old
entries and that value. This also covers filling a hole and deleting a key. -/
theorem set_mem {s : Sparse} {i : Nat} {w : Option Owned} {v : Owned} {o : ObjId}
    (h : s.set? i w = some v) (ho : o ∈ v.handles) :
    o ∈ s.handles ∨ ∃ x, w = some x ∧ o ∈ x.handles := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  by_cases old : o ∈ s.handles
  · exact .inl old
  right
  have pos : 0 < (s.put i u).handles.count o := List.count_pos_iff.mpr ho
  have eq := put_count o s i u
  rw [List.count_eq_zero_of_not_mem old] at eq
  have added : 0 < count o u := by omega
  rw [← unpack_pack hu]
  cases u with
  | none => cases added
  | some ps =>
    cases ps with
    | nil => cases added
    | full _ _ | vacant _ => exact ⟨_, rfl, List.count_pos_iff.mp added⟩

end Kernel.Sparse
