module

public import Whitefoot.RaceByEvents

/-!
# A race of two neighbouring runs of events

Where a trace ends in the events of one step and then those of another, an
access of the first and a conflicting access of the second race unless one of
the five orders leads from an event of the first step to one of the second no
later than the conflicting access (`race_of_apart`). Nothing lies between the
two steps, so a chain of the orders from the one access to the other has a
link that crosses from the first step to the second (`crossing`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over L1's traces.
-/

@[expose] public section


namespace Kernel.AdjacentRace

/-- A chain of the orders from before index `k` to an index at or after it has
a link that crosses `k`. -/
theorem crossing {t : Array Event} {i j k : Nat}
    (h : Relation.TransGen (fun a b => direct t a b = true) i j) :
    i < k → k ≤ j → ∃ x y, i ≤ x ∧ x < k ∧ k ≤ y ∧ y ≤ j ∧ direct t x y = true := by
  induction h with
  | single h => exact fun lo hi => ⟨i, _, Nat.le_refl _, lo, hi, Nat.le_refl _, h⟩
  | @tail b d path last ih =>
    intro lo hi
    have less := (transGen_lt path).1
    have next := (direct_lt last).1
    by_cases below : b < k
    · exact ⟨b, d, Nat.le_of_lt less, below, hi, Nat.le_refl _, last⟩
    · obtain ⟨x, y, h1, h2, h3, h4, h5⟩ := ih lo (Nat.le_of_not_lt below)
      exact ⟨x, y, h1, h2, h3, Nat.le_trans h4 (Nat.le_of_lt next), h5⟩

/-- An access `e` of the run `F` and a conflicting access `e'` of the run after
it race where no order leads from an event of `F` to `e'` or an event of its
run before it. -/
theorem race_of_apart {t : Array Event} {pre F G₁ G₂ : List Event} {e e' : Event}
    (ht : t.toList = pre ++ (F ++ (G₁ ++ e' :: G₂))) (he : e ∈ F) (hc : conflictE e e' = true)
    (no : ∀ x ∈ F, ∀ y ∈ G₁ ++ [e'], directE x y = false) : Race t := by
  obtain ⟨F₁, F₂, split⟩ := List.append_of_mem he
  have short : F₁.length < F.length := by
    rw [split]
    simp
  have here : F[F₁.length]? = some e := by
    rw [split]
    simp
  have look : ∀ i : Nat, t[i]? = (pre ++ (F ++ (G₁ ++ e' :: G₂)))[i]? := by
    intro i
    rw [← ht, Array.getElem?_toList]
  have first : t[pre.length + F₁.length]? = some e := by
    rw [look, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left short]
    exact here
  have second : t[pre.length + (F.length + G₁.length)]? = some e' := by
    rw [look, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have inside : pre.length + (F.length + G₁.length) < t.size := by
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp second
    exact lt
  refine races_intro (i := pre.length + F₁.length) (by omega) inside
    ((conflict_eq_conflictE first second).trans hc) fun path => ?_
  obtain ⟨x, y, lo, mid, mid', hi, link⟩ :=
    crossing (k := pre.length + F.length) path (by omega) (by omega)
  have ys : y < t.size := by omega
  obtain ⟨a, ha⟩ : ∃ a, t[x]? = some a := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨b, hb⟩ : ∃ b, t[y]? = some b := ⟨_, Array.getElem?_eq_getElem ys⟩
  obtain ⟨x', rfl⟩ : ∃ x', x = pre.length + x' := ⟨x - pre.length, by omega⟩
  obtain ⟨y', rfl⟩ : ∃ y', y = pre.length + (F.length + y') := ⟨y - pre.length - F.length, by omega⟩
  have memA : a ∈ F := by
    have h := ha
    rw [look, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left (show x' < F.length by omega)] at h
    exact List.mem_of_getElem? h
  have memB : b ∈ G₁ ++ [e'] := by
    have h := hb
    rw [look, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h
    rcases Nat.lt_or_eq_of_le (show y' ≤ G₁.length by omega) with less | eq
    · rw [List.getElem?_append_left less] at h
      exact List.mem_append_left _ (List.mem_of_getElem? h)
    · rw [eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero] at h
      cases h
      exact List.mem_append_right _ List.mem_cons_self
  rw [direct_eq_directE ha hb (by omega), no a memA b memB] at link
  cases link

end Kernel.AdjacentRace
