module

public import Whitefoot.TypeProof.Dependencies

/-! # Backward paths for FN-6

One search serves both function slots and template vertices. Its invariant
allows the caller to track any route predicate closed under prepending an
arc. Only the template search needs to retain the route in a diagnostic. -/

@[expose] public section


namespace Kernel.L3.WrittenGraph

variable {α β : Type} [DecidableEq α]

theorem mem_distinct {xs : List α} {x : α} : x ∈ distinct xs ↔ x ∈ xs := by
  rw [distinct, List.mem_eraseDups]

theorem mem_atKey {xs : List (α × β)} {k : α} {v : β} :
    v ∈ atKey xs k ↔ (k, v) ∈ xs := by
  rw [atKey, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, h, eq⟩
    change (if a = k then some b else none) = some v at eq
    split at eq
    · subst a
      cases eq
      exact h
    · contradiction
  · exact fun h => ⟨(k, v), h, by simp⟩

theorem mem_groups {xs : List (α × β)} {k : α} {vs : List β} :
    (k, vs) ∈ groups xs ↔ k ∈ xs.map Prod.fst ∧ vs = atKey xs k := by
  rw [groups, List.mem_map]
  constructor
  · rintro ⟨j, hj, eq⟩
    cases eq
    exact ⟨mem_distinct.mp hj, rfl⟩
  · rintro ⟨hj, rfl⟩
    exact ⟨k, mem_distinct.mpr hj, rfl⟩

theorem mem_predecessors {es : List (α × α)} {x y : α} :
    x ∈ predecessors (incoming es) y ↔ (x, y) ∈ es := by
  simp only [predecessors, incoming, List.mem_flatten, mem_atKey, mem_groups]
  constructor
  · rintro ⟨_, ⟨_, rfl⟩, hx⟩
    obtain ⟨⟨u, v⟩, h, eq⟩ := List.mem_map.mp (mem_atKey.mp hx)
    cases eq
    exact h
  · intro h
    have hm : (y, x) ∈ es.map Prod.swap := List.mem_map.mpr ⟨(x, y), h, rfl⟩
    exact ⟨_, ⟨List.mem_map.mpr ⟨_, hm, rfl⟩, rfl⟩, mem_atKey.mpr hm⟩

def Has (seen : Paths α) (x : α) := ∃ p, (x, p) ∈ seen

omit [DecidableEq α] in
private theorem has_iff {seen : Paths α} {x : α} : Has seen x ↔ x ∈ seen.map Prod.fst := by
  constructor
  · rintro ⟨p, h⟩
    exact List.mem_map.mpr ⟨_, h, rfl⟩
  · intro h
    obtain ⟨⟨y, p⟩, hp, eq⟩ := List.mem_map.mp h
    change y = x at eq
    subst y
    exact ⟨p, hp⟩

variable {es : List (α × α)} {q : α} {done : List α} {seen : Paths α}
  {arc : α → α → Prop} {route : α → List α → Prop}

structure Valid (es : List (α × α)) (q : α) (arc : α → α → Prop)
    (route : α → List α → Prop) (done : List α) (seen : Paths α) : Prop where
  root : Has seen q
  sound : ∀ x p, (x, p) ∈ seen → Walk arc x q ∧ route x p
  unique : done.Nodup
  covered : done ⊆ q :: es.map Prod.fst
  closed : ∀ y ∈ done, ∀ x, arc x y → Has seen x

omit [DecidableEq α] in
private theorem covers (edges : ∀ x y, (x, y) ∈ es ↔ arc x y)
    {x : α} (h : Walk arc x q) : x ∈ q :: es.map Prod.fst := by
  cases h with
  | refl => exact List.mem_cons_self
  | next x y _ h _ => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(x,y), (edges x y).mpr h, rfl⟩)

private theorem advance (edges : ∀ x y, (x, y) ∈ es ↔ arc x y)
    (prepend : ∀ x y p, arc x y → route y p → route x (y :: p))
    (h : Valid es q arc route done seen) {y p} (hy : (y, p) ∈ seen) (fresh : y ∉ done) :
    Valid es q arc route (y :: done) (extend (incoming es) seen y p) := by
  have keep : ∀ x, Has seen x → Has (extend (incoming es) seen y p) x := by
    rintro x ⟨r, hr⟩
    exact ⟨r, List.mem_append.mpr (.inl hr)⟩
  obtain ⟨walkY, routeY⟩ := h.sound _ _ hy
  refine ⟨keep _ h.root, ?_, List.nodup_cons.mpr ⟨fresh, h.unique⟩, ?_, ?_⟩
  · intro x r hr
    rcases List.mem_append.mp hr with old | new
    · exact h.sound _ _ old
    obtain ⟨z, hz, eq⟩ := List.mem_map.mp new
    cases eq
    have edge := (edges _ y).mp (mem_predecessors.mp (List.mem_filter.mp (mem_distinct.mp hz)).1)
    exact ⟨.next _ _ _ edge walkY, prepend _ _ _ edge routeY⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | old
    · exact covers edges walkY
    · exact h.covered old
  · intro z hz x edge
    rcases List.mem_cons.mp hz with rfl | old
    · by_cases known : x ∈ seen.map Prod.fst
      · exact keep _ (has_iff.mpr known)
      · refine ⟨_, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x, ?_, rfl⟩))⟩
        exact mem_distinct.mpr (List.mem_filter.mpr
          ⟨mem_predecessors.mpr ((edges _ _).mpr edge), decide_eq_true known⟩)
    · exact keep _ (h.closed z old x edge)

def Complete (q : α) (arc : α → α → Prop) (route : α → List α → Prop)
    (seen : Paths α) : Prop :=
  (∀ x p, (x, p) ∈ seen → Walk arc x q ∧ route x p) ∧
  ∀ x, Walk arc x q → Has seen x

omit [DecidableEq α] in
private theorem finish (h : Valid es q arc route done seen)
    (exhausted : ∀ x p, (x, p) ∈ seen → x ∈ done) : Complete q arc route seen := by
  have back : ∀ x y, Walk arc x y → Has seen y → Has seen x := by
    intro x y hx
    induction hx with
    | refl => exact id
    | next x y _ edge _ ih =>
      intro last
      obtain ⟨p, hp⟩ := ih last
      exact h.closed y (exhausted _ _ hp) x edge
  exact ⟨h.sound, fun x hx => back x q hx h.root⟩

private theorem walk_complete (edges : ∀ x y, (x, y) ∈ es ↔ arc x y)
    (prepend : ∀ x y p, arc x y → route y p → route x (y :: p))
    (n : Nat) (bound : es.length + 1 ≤ n + done.length)
    (h : Valid es q arc route done seen) :
    Complete q arc route (walk (incoming es) n done seen) := by
  induction n generalizing done seen with
  | zero =>
    apply finish h
    intro x p hp
    apply Classical.byContradiction
    intro fresh
    have h' := advance edges prepend h hp fresh
    have le := h'.unique.length_le_of_subset h'.covered
    simp only [List.length_cons, List.length_map] at le
    omega
  | succ n ih =>
    rw [walk]
    cases hit : seen.find? (fun row => decide (row.1 ∉ done)) with
    | none =>
      apply finish h
      intro x p hp
      apply Classical.byContradiction
      intro fresh
      exact (List.find?_eq_none.mp hit _ hp) (decide_eq_true fresh)
    | some row =>
      obtain ⟨y, p⟩ := row
      have fresh := List.find?_some hit
      change decide (y ∉ done) = true at fresh
      have h' := advance edges prepend h (List.mem_of_find?_eq_some hit) (of_decide_eq_true fresh)
      exact ih (by simp only [List.length_cons]; omega) h'

theorem paths_spec (qs : List α) (edges : ∀ x y, (x, y) ∈ es ↔ arc x y)
    (root : route q []) (prepend : ∀ x y p, arc x y → route y p → route x (y :: p)) (x : α) :
    (∀ p, ((q, x), p) ∈ paths es qs → q ∈ qs ∧ Walk arc x q ∧ route x p) ∧
    (q ∈ qs → Walk arc x q → ∃ p, ((q, x), p) ∈ paths es qs) := by
  have initial : Valid es q arc route [] [(q, [])] := by
    refine ⟨⟨[], List.mem_cons_self⟩, ?_, .nil, by simp, by simp⟩
    intro z p hp
    cases List.mem_singleton.mp hp
    exact ⟨.refl _, root⟩
  have hc := walk_complete edges prepend (es.length + 1) (by simp) initial
  unfold paths
  constructor
  · intro p hp
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨⟨z, t⟩, ht, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨mem_distinct.mp hr, hc.1 _ _ ht⟩
  · intro hq hx
    obtain ⟨p, hp⟩ := hc.2 x hx
    exact ⟨p, List.mem_flatMap.mpr ⟨q, mem_distinct.mpr hq,
      List.mem_map.mpr ⟨(x, p), hp, rfl⟩⟩⟩

end Kernel.L3.WrittenGraph
