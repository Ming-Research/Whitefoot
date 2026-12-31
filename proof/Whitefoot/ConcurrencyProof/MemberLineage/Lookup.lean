module

public import Whitefoot.ConcurrencyProof.MemberLineage.Origins

/-! # Updating one strand and appending its children

Use the interpreter's lookup throughout. In particular, appending a
batch preserves every successful earlier lookup. Each new identity is
outside every previously reserved origin.
-/

@[expose] public section


namespace Kernel.Lineage

variable {P : Type} {m n : Machine P} {st t : Strand P} {x : StrandId}
  {extra : List (Strand P)}

private theorem mapped (t : Strand P) (x : StrandId) (xs : List (Strand P)) :
    (xs.map fun a => if a.id == t.id then t else a).find? (·.id == x) =
      (xs.find? (·.id == x)).map (fun a => if x = t.id then t else a) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.find?_cons, List.find?_cons, ih]
    by_cases same : a.id = t.id
    · by_cases hit : t.id = x
      · simp [same, hit]
      · have miss : (t.id == x) = false := by simp [hit]
        simp [same, miss]
    · by_cases hit : a.id = x
      · subst x; simp [same]
      · have miss : (a.id == x) = false := by simp [hit]
        simp [same, miss]

private theorem appended (x : StrandId) (xs ys : List (Strand P)) :
    ((xs ++ ys).find? (·.id == x)) =
      match xs.find? (·.id == x) with
      | some t => some t
      | none => ys.find? (·.id == x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.cons_append, List.find?_cons, ih, List.find?_cons]
    cases hit : a.id == x <;> rfl

/-- The only structural change to the strand list in a step that
continues execution. -/
structure Update (m n : Machine P) (t : Strand P) (extra : List (Strand P)) : Prop where
  strands : n.strands = (m.strands ++ extra).map fun a => if a.id == t.id then t else a
  existing : Present m t.id
  new : ∀ v ∈ extra, ¬ Reserved m v.id

theorem Update.old (h : Update m n t extra) (get : m.strand? x = some st) :
    n.strand? x = some (if x = t.id then t else st) := by
  unfold Machine.strand? at get ⊢
  rw [h.strands, mapped, appended, get]
  rfl

theorem Update.here (h : Update m n t extra) : n.strand? t.id = some t := by
  obtain ⟨v, hv⟩ := h.existing
  simpa using h.old hv

theorem Update.other (h : Update m n t extra) (get : m.strand? x = some st) (diff : x ≠ t.id) :
    n.strand? x = some st := by
  rw [h.old get, ite_eq_right diff]

theorem Update.absent (h : Update m n t extra) (miss : m.strand? x = none) :
    n.strand? x = extra.find? (·.id == x) := by
  have diff : x ≠ t.id := by
    intro eq
    obtain ⟨v, hv⟩ := h.existing
    rw [eq, hv] at miss
    contradiction
  unfold Machine.strand? at miss ⊢
  rw [h.strands, mapped, appended, miss]
  cases extra.find? (·.id == x) <;> simp [diff]

theorem Update.classify (h : Update m n t extra) (get : n.strand? x = some st) :
    st = t ∨ (m.strand? x = some st ∧ x ≠ t.id) ∨ st ∈ extra := by
  cases hx : m.strand? x with
  | none =>
    rw [h.absent hx] at get
    exact .inr (.inr (List.mem_of_find?_eq_some get))
  | some v =>
    by_cases same : x = t.id
    · rw [same] at get
      exact .inl (Option.some.inj (get.symm.trans h.here))
    · have eq := Option.some.inj ((h.other hx same).symm.trans get)
      subst st
      exact .inr (.inl ⟨rfl, same⟩)

theorem Update.present (h : Update m n t extra) (mem : st ∈ extra) : Present n st.id := by
  cases hx : m.strand? st.id with
  | some v => exact ⟨_, h.old hx⟩
  | none =>
    rw [Present, h.absent hx]
    cases get : extra.find? (·.id == st.id) with
    | some v => exact ⟨v, rfl⟩
    | none =>
      have miss := List.find?_eq_none.mp get st mem
      simp at miss

theorem Update.growth (h : Update m n t extra)
    (numbers : ∀ x, (m.counts x).acts ≤ (n.counts x).acts)
    (started : ∀ x, (m.counts x).started ≤ (n.counts x).started) : Growth m n := by
  refine ⟨numbers, started, ?_, ?_⟩
  · rintro x ⟨v, hv⟩
    exact ⟨_, h.old hv⟩
  · rintro x used ⟨v, hv⟩
    have eq := foundId hv
    rcases h.classify hv with rfl | ⟨old, _⟩ | added
    · rw [← eq]; exact h.existing
    · exact ⟨_, old⟩
    · exact False.elim (h.new v added (by rw [eq]; exact used))

end Kernel.Lineage
