module

public import Whitefoot.Sparse
public import Whitefoot.OpProof.WindowFacts

/-! # Reads after a part update

Both the frame property of concurrent steps and symbolic state updates
use these laws for ordinary and keyed children, at any nesting depth.
-/

@[expose] public section


namespace Kernel.Owned

/-- A write reconstructs every ancestor. Its target now has the supplied
optional content. No other path changes if neither path prefixes the other. -/
theorem setAt_reads : ∀ (rest : Path) (i : Nat) (w w' : Owned) (x : Option Owned),
    w.setAt (i :: rest) x = some w' →
    w'.at? (i :: rest) = x ∧ ∀ q : Path, ¬ (i :: rest) <+: q → ¬ q <+: (i :: rest) →
      w'.at? q = w.at? q := by
  intro rest
  induction rest with
  | nil =>
    intro i w w' x h
    cases w
    case agg hp tg ps =>
      simp only [Owned.setAt] at h
      obtain ⟨ps', hps, rfl⟩ := WinFacts.map_some h
      constructor
      · rw [Owned.at?, WinFacts.get?_set?_self ps i x ps' hps]
        cases x <;> rfl
      · intro q h1 h2
        cases q with
        | nil => exact False.elim (h2 ⟨[i], rfl⟩)
        | cons j tail =>
          have hji : j ≠ i := by
            intro he
            subst j
            exact h1 ⟨tail, rfl⟩
          simp only [Owned.at?, WinFacts.get?_set?_ne ps i x ps' j hps hji]
    case keyed s =>
      obtain ⟨s', rfl, same⟩ := Sparse.set_spec (s := s) (i := i) (w := x) h
      constructor
      · rw [Owned.at?, same, ite_eq_left rfl]
        cases x <;> rfl
      · intro q h1 h2
        cases q with
        | nil => exact False.elim (h2 ⟨[i], rfl⟩)
        | cons j tail =>
          have ne : j ≠ i := by
            rintro rfl
            exact h1 ⟨tail, rfl⟩
          simp only [Owned.at?, same, ite_eq_right ne]
    all_goals simp [Owned.setAt] at h
  | cons k ks ih =>
    intro i w w' x h
    cases w
    case agg hp tg ps =>
      simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      next child hchild =>
        split at h
        next changed hchanged =>
          obtain ⟨ps', hps, rfl⟩ := WinFacts.map_some h
          obtain ⟨hself, hapart⟩ := ih k child changed x hchanged
          have hnew := WinFacts.get?_set?_self ps i (some changed) ps' hps
          constructor
          · simp only [Owned.at?, hnew, hself]
          · intro q h1 h2
            cases q with
            | nil => exact False.elim (h2 ⟨i :: k :: ks, rfl⟩)
            | cons j tail =>
              by_cases he : j = i
              · subst j
                have htail : child.at? tail = changed.at? tail := by
                  symm
                  apply hapart
                  · rintro ⟨s, hs⟩
                    exact h1 ⟨s, by rw [List.cons_append, hs]⟩
                  · rintro ⟨s, hs⟩
                    exact h2 ⟨s, by rw [List.cons_append, hs]⟩
                simp only [Owned.at?, hnew, hchild, htail]
              · simp only [Owned.at?, WinFacts.get?_set?_ne ps i _ ps' j hps he]
        next => cases h
      next => cases h
    case keyed s =>
      simp only [Owned.setAt, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
      split at h <;> try contradiction
      rename_i child hchild
      split at h <;> try contradiction
      rename_i changed hchanged
      obtain ⟨s', rfl, same⟩ := Sparse.set_spec h
      obtain ⟨hself, hapart⟩ := ih k child changed x hchanged
      constructor
      · rw [Owned.at?, same, ite_eq_left rfl]
        exact hself
      · intro q h1 h2
        cases q with
        | nil => exact False.elim (h2 ⟨i :: k :: ks, rfl⟩)
        | cons j tail =>
          by_cases he : j = i
          · subst j
            simp only [Owned.at?, same, ↓reduceIte, hchild]
            apply hapart
            · rintro ⟨suffix, hs⟩
              exact h1 ⟨suffix, by rw [List.cons_append, hs]⟩
            · rintro ⟨suffix, hs⟩
              exact h2 ⟨suffix, by rw [List.cons_append, hs]⟩
          · simp only [Owned.at?, same, ite_eq_right he]
    all_goals simp [Owned.setAt] at h

end Kernel.Owned
