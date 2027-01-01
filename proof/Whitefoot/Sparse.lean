module

public import Whitefoot.Value

/-! # Stability of logical entry places

The gap before a cell counts default entries. Insertion splits a gap and
removal combines two gaps. Neither operation changes any other index.
-/

@[expose] public section


namespace Kernel.Sparse

/-- The keys of a component are the indices it stores an entry for. -/
theorem mem_keys : ∀ {s : Sparse} {n : Nat}, n ∈ s.keys ↔ s.find? n ≠ none
  | .nil _, n => by simp [Sparse.keys, Sparse.find?]
  | .cell gap ps rest, n => by
    simp only [Sparse.keys, List.mem_cons, List.mem_map, mem_keys (s := rest), Sparse.find?]
    by_cases below : n < gap
    · simp only [below, ↓reduceIte, ne_eq, not_true_eq_false, iff_false]
      rintro (rfl | ⟨k, _, eq⟩) <;> omega
    · by_cases here : n = gap
      · simp [here]
      · simp only [below, here, ↓reduceIte, false_or]
        constructor
        · rintro ⟨k, h, eq⟩
          rwa [show n - (gap + 1) = k by omega]
        · exact fun h => ⟨n - (gap + 1), h, by omega⟩

/-- An index with no entry reads as the default. -/
theorem get_unstored {s : Sparse} {n : Nat} (h : s.find? n = none) :
    s.get n = some (Sparse.absent s.numbers n) := by
  simp [Sparse.get, h, Sparse.unpack]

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

/-! ## Defaults -/

theorem parts_ne_nil (w : EntryFill) : w.parts ≠ .nil := by
  cases w <;> simp [EntryFill.parts]

theorem parts_handles (w : EntryFill) : w.parts.handles = [] := by
  cases w <;> simp [EntryFill.parts, Parts.handles, Owned.handles]

theorem parts_allocations (w : EntryFill) : w.parts.allocations = 0 := by
  cases w <;> simp [EntryFill.parts, Parts.allocations, Owned.allocations]

/-- A filled default's payload tells it from every other. -/
theorem parts_injective {v w : EntryFill} (h : v.parts = w.parts) : v = w := by
  cases v <;> cases w <;> simp only [EntryFill.parts, Parts.full.injEq, Owned.int.injEq, Owned.agg.injEq,
    reduceCtorEq, eq_self, and_true, true_and] at h
  · rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · rename_i a b
    cases a <;> cases b <;> first | rfl | (exact absurd h (by decide))

/-- An absent entry tells its default from every other. -/
theorem absent_injective {a b : EntryDefault} {i : Nat} (h : absent a i = absent b i) : a = b := by
  cases a with
  | map x =>
    cases b with
    | map y => cases x <;> cases y <;> first | rfl | simp [absent] at h
    | filled w => cases x <;> simp [absent] at h
  | filled v =>
    cases b with
    | map y => cases y <;> simp [absent] at h
    | filled w =>
      simp only [absent, Owned.agg.injEq, true_and] at h
      rw [parts_injective h]

/-- What an entry that stores a payload reads as. -/
theorem present_cases (k : EntryDefault) (ps : Parts) :
    present k ps = .agg false 1 ps ∨
      present k ps = .agg false 0 .nil ∧ ∃ w, k = .filled w ∧ ps = w.parts := by
  cases k with
  | map b => exact .inl rfl
  | filled w =>
    by_cases eq : ps = w.parts
    · exact .inr ⟨by simp [present, eq], w, rfl, eq⟩
    · exact .inl (by simp [present, eq])

theorem present_handles (k : EntryDefault) (ps : Parts) : (present k ps).handles = ps.handles := by
  rcases present_cases k ps with eq | ⟨eq, w, _, rfl⟩
  · rw [eq, Owned.handles]
  · rw [eq, parts_handles, Owned.handles, Parts.handles]

theorem present_allocations (k : EntryDefault) (ps : Parts) :
    (present k ps).allocations = ps.allocations := by
  rcases present_cases k ps with eq | ⟨eq, w, _, rfl⟩
  · rw [eq]
    simp [Owned.allocations]
  · rw [eq, parts_allocations]
    simp [Owned.allocations, Parts.allocations]

/-- An entry that stores a handle reads as `Some`. -/
theorem present_of_handle {k : EntryDefault} {ps : Parts} {o : ObjId} (h : o ∈ ps.handles) :
    present k ps = .agg false 1 ps := by
  rcases present_cases k ps with eq | ⟨_, w, _, rfl⟩
  · exact eq
  · rw [parts_handles] at h
    cases h

theorem unpack_present {k : EntryDefault} {i : Nat} {ps : Parts} (h : ps ≠ .nil) :
    unpack k i (some ps) = some (present k ps) := by
  cases ps with
  | nil => exact absurd rfl h
  | vacant r => rfl
  | full v r => rfl

/-- What an entry stores for `Some` with a nonempty payload reads as it. -/
theorem unpack_stored {k : EntryDefault} {i : Nat} {ps : Parts} (h : ps ≠ .nil) :
    unpack k i (stored k ps) = some (.agg false 1 ps) := by
  cases k with
  | map b => exact unpack_present h
  | filled w =>
    by_cases eq : ps = w.parts
    · simp [stored, eq, unpack, absent]
    · simp only [stored, eq, ↓reduceIte]
      rw [unpack_present h]
      simp [present, eq]

/-- An entry takes `Some` with a nonempty payload. -/
theorem pack_some {k : EntryDefault} {i : Nat} {ps : Parts} (h : ps ≠ .nil) :
    pack k i (some (.agg false 1 ps)) = some (stored k ps) := by
  cases ps with
  | nil => exact absurd rfl h
  | vacant r => rfl
  | full v r => rfl

theorem unpack_other {k : EntryDefault} {i : Nat} {v : Owned} {u : Option Parts}
    (h : packOther k i v = some u) : unpack k i u = some v := by
  cases k with
  | map b =>
    simp only [packOther] at h
    split at h
    · rename_i eq
      cases h
      rw [eq]
      rfl
    · cases h
  | filled w =>
    simp only [packOther] at h
    split at h
    · rename_i eq
      cases h
      rw [unpack_present (parts_ne_nil w), eq]
      simp [present]
    · cases h

theorem pack_unpack (k : EntryDefault) (i : Nat) (w : Option Parts) : pack k i (unpack k i w) = some w := by
  cases k with
  | map b =>
    cases w with
    | none => cases b <;> simp [unpack, absent, pack, packOther]
    | some ps => cases ps <;> rfl
  | filled f =>
    cases w with
    | none =>
      show pack (.filled f) i (some (.agg false 1 f.parts)) = _
      rw [pack_some (parts_ne_nil f)]
      simp [stored]
    | some ps =>
      by_cases nil : ps = .nil
      · subst nil
        rfl
      rw [unpack_present nil]
      by_cases eq : ps = f.parts
      · have blank : present (.filled f) ps = .agg false 0 .nil := by simp [present, eq]
        rw [blank, eq]
        show packOther (.filled f) i (.agg false 0 .nil) = _
        simp [packOther]
      · have kept : present (.filled f) ps = .agg false 1 ps := by simp [present, eq]
        rw [kept, pack_some nil]
        simp [stored, eq]

theorem unpack_pack {k : EntryDefault} {i : Nat} {w : Option Owned} {u : Option Parts}
    (h : pack k i w = some u) : unpack k i u = w := by
  unfold pack at h
  split at h
  · cases h; rfl
  · cases h; exact unpack_stored (by simp)
  · cases h; exact unpack_stored (by simp)
  · exact unpack_other h

theorem numbers_skip (n : Nat) (s : Sparse) : (skip n s).numbers = s.numbers := by
  cases s <;> rfl

theorem numbers_put : ∀ (s : Sparse) (i : Nat) (w : Option Parts), (s.put i w).numbers = s.numbers
  | .nil b, i, w => by cases w <;> rfl
  | .cell k ps tail, i, w => by
    simp only [put]
    split
    · cases w <;> rfl
    · split
      · cases w
        · exact numbers_skip _ _
        · rfl
      · exact numbers_put tail _ w

/-- Past its last cell a sequence stores nothing. -/
theorem find_far : ∀ s : Sparse, ∃ n, ∀ i, n ≤ i → s.find? i = none
  | .nil _ => ⟨0, fun _ _ => rfl⟩
  | .cell k ps tail => by
    obtain ⟨n, far⟩ := find_far tail
    refine ⟨n + (k + 1), fun i le => ?_⟩
    have n1 : ¬ i < k := by omega
    have n2 : i ≠ k := by omega
    simp only [find?, n1, n2, ↓reduceIte]
    exact far _ (by omega)

theorem put_find : ∀ (s : Sparse) (i : Nat), s.put i (s.find? i) = s
  | .nil _, _ => rfl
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
  | .nil _, i, w => by cases w <;> simp [put, find?, skip]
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

/-- Two sequences with one default whose stored payloads agree at every index
are one: a cell stores an entry at its index, so the cells and their gaps
follow. -/
theorem find_ext : ∀ (a b : Sparse), a.numbers = b.numbers → (∀ i, a.find? i = b.find? i) → a = b
  | .nil _, .nil _, d, _ => congrArg Sparse.nil d
  | .nil _, .cell k _ _, _, h => by
    have e := h k
    simp [find?] at e
  | .cell k _ _, .nil _, _, h => by
    have e := h k
    simp [find?] at e
  | .cell k ps t, .cell k' ps' t', d, h => by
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
    rw [find_ext t t' d fun i => by
      have e := h (i + (k + 1))
      have n1 : ¬ (i + (k + 1) < k) := by omega
      have n2 : i + (k + 1) ≠ k := by omega
      simp only [find?, n1, n2, ↓reduceIte, Nat.add_sub_cancel] at e
      exact e]

/-- Sequences that read alike at every index are one: an index past the cells
of both shows the default. -/
theorem get_ext {s t : Sparse} (h : ∀ i, s.get i = t.get i) : s = t := by
  have default : s.numbers = t.numbers := by
    obtain ⟨m, hm⟩ := find_far s
    obtain ⟨n, hn⟩ := find_far t
    have e := h (m + n)
    simp only [get, hm _ (Nat.le_add_right m n), hn _ (Nat.le_add_left n m), unpack] at e
    exact absent_injective (Option.some.inj e)
  refine find_ext s t default fun i => ?_
  have eq := congrArg (pack t.numbers i) (h i)
  simp only [get, default, pack_unpack] at eq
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
  | .nil _, i, j, w => by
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
  simp only [get, find_put, numbers_put]
  split
  · rename_i eq
    rw [eq]
    exact unpack_pack hu
  · rfl

/-- A changed map keeps its default. -/
theorem set_numbers {s : Sparse} {i : Nat} {w : Option Owned} {v : Owned} (h : s.set? i w = some v) :
    ∀ s', v = .keyed s' → s'.numbers = s.numbers := by
  rintro s' rfl
  obtain ⟨u, _, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact numbers_put s i u

/-- A default holds no handle. -/
theorem absent_handles (k : EntryDefault) (i : Nat) : (absent k i).handles = [] := by
  cases k with
  | map b => cases b <;> simp [absent, Owned.handles, Parts.handles]
  | filled w => simp [absent, Owned.handles, parts_handles]

theorem absent_allocations (k : EntryDefault) (i : Nat) : (absent k i).allocations = 0 := by
  cases k with
  | map b => cases b <;> simp [absent, Owned.allocations, Parts.allocations]
  | filled w => simp [absent, Owned.allocations, parts_allocations]

theorem find_mem {o : ObjId} {ps : Parts} : ∀ (s : Sparse) (i : Nat),
    s.find? i = some ps → o ∈ ps.handles → o ∈ s.handles
  | .nil _, _, h, _ => by cases h
  | .cell k qs tail, i, h, ho => by
    simp only [find?] at h
    split at h
    · cases h
    split at h
    · cases h
      exact List.mem_append_left _ ho
    · exact List.mem_append_right _ (find_mem tail _ h ho)

theorem get_mem {o : ObjId} {v : Owned} (s : Sparse) (i : Nat)
    (h : s.get i = some v) (ho : o ∈ v.handles) : o ∈ s.handles := by
  unfold get at h
  cases stored : s.find? i with
  | none =>
    rw [stored] at h
    cases h
    rw [absent_handles] at ho
    cases ho
  | some ps =>
    rw [stored] at h
    by_cases nil : ps = .nil
    · subst nil
      cases h
    rw [unpack_present nil] at h
    obtain rfl := Option.some.inj h
    rw [present_handles] at ho
    exact find_mem s i stored ho

/-- A vacant entry and an absent one both hold zero handles. -/
def count (o : ObjId) (w : Option Parts) : Nat :=
  match w with
  | none => 0
  | some ps => ps.handles.count o

theorem put_count (o : ObjId) : ∀ (s : Sparse) (i : Nat) (w : Option Parts),
    (s.put i w).handles.count o + count o (s.find? i) = s.handles.count o + count o w
  | .nil _, i, w => by cases w <;> simp [put, handles, find?, count]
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
    | full _ _ | vacant _ =>
      refine ⟨_, rfl, ?_⟩
      rw [present_handles]
      exact List.count_pos_iff.mp added

end Kernel.Sparse
