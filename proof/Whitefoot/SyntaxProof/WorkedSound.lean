module

public import Whitefoot.SyntaxProof.Shared
public import Whitefoot.SyntaxProof.WorkedFacts

/-!
# The checker of a literal record's derivation trees is sound

A tail `rhsRests` gives follows a prefix of trees that the right-hand side
derives, each tree a `Shapes` derivation (`WorkedChars.lean`).
-/

@[expose] public section


namespace Kernel

/-- A tail the checker gives follows a prefix the right-hand side derives. -/
theorem rhsRests_sound (sat : CTok → Terminal → Bool)
    (hsat : ∀ t x, sat t x = true → satisfies t.tok x = true) :
    ∀ (f : Nat) (e : Ebnf) (ts r : List CTree), r ∈ rhsRests sat f e ts →
      ∃ pre, ts = pre ++ r ∧ Shapes e (CTree.toTreeList pre) := by
  intro f
  induction f with
  | zero => intro e ts r h; simp [rhsRests] at h
  | succ f ih =>
    intro e ts r h
    cases e with
    | term x =>
      rcases ts with _ | ⟨c, rest⟩
      · simp [rhsRests] at h
      · cases c with
        | leaf t =>
          simp only [rhsRests] at h
          by_cases hs : sat t x = true
          · rw [ite_eq_left hs, List.mem_singleton] at h
            refine ⟨[CTree.leaf t], by simp [h], ?_⟩
            simp only [CTree.toTreeList, CTree.toTree]
            exact Shapes.term (hsat t x hs)
          · rw [ite_eq_right hs] at h
            simp at h
        | node p kids => simp [rhsRests] at h
    | ref name =>
      rcases ts with _ | ⟨c, rest⟩
      · simp [rhsRests] at h
      · cases c with
        | leaf t => simp [rhsRests] at h
        | node p kids =>
          simp only [rhsRests] at h
          by_cases hp : p = name
          · rw [ite_eq_left hp] at h
            cases hpr : production? name with
            | none => simp [hpr] at h
            | some pr =>
              simp only [hpr] at h
              by_cases ha : (rhsRests sat f pr.rhs kids).any List.isEmpty = true
              · rw [ite_eq_left ha, List.mem_singleton] at h
                obtain ⟨r', hr', he⟩ := List.any_eq_true.mp ha
                have hr0 : r' = [] := List.isEmpty_iff.mp he
                rw [hr0] at hr'
                obtain ⟨pre, hk, hs⟩ := ih pr.rhs kids [] hr'
                rw [List.append_nil] at hk
                rw [← hk] at hs
                refine ⟨[CTree.node p kids], by simp [h], ?_⟩
                simp only [CTree.toTreeList, CTree.toTree]
                rw [hp]
                exact Shapes.ref hpr hs
              · rw [ite_eq_right ha] at h
                simp at h
          · rw [ite_eq_right hp] at h
            simp at h
    | seq xs =>
      rcases xs with _ | ⟨x, xs⟩
      · simp only [rhsRests, List.mem_singleton] at h
        exact ⟨[], by simp [h], Shapes.seqNil⟩
      · simp only [rhsRests, List.mem_flatMap] at h
        obtain ⟨m, hm, hr⟩ := h
        obtain ⟨a1, h1, s1⟩ := ih x ts m hm
        obtain ⟨a2, h2, s2⟩ := ih (.seq xs) m r hr
        refine ⟨a1 ++ a2, by simp [h1, h2], ?_⟩
        rw [CTree.toTreeList_append]
        exact Shapes.seqCons s1 s2
    | alt xs =>
      simp only [rhsRests, List.mem_flatMap] at h
      obtain ⟨x, hx, hr⟩ := h
      obtain ⟨pre, h1, s1⟩ := ih x ts r hr
      exact ⟨pre, h1, Shapes.alt hx s1⟩
    | opt x =>
      simp only [rhsRests, List.mem_cons] at h
      rcases h with h | h
      · exact ⟨[], by simp [h], Shapes.optNone⟩
      · obtain ⟨pre, h1, s1⟩ := ih x ts r h
        exact ⟨pre, h1, Shapes.optSome s1⟩
    | star x =>
      simp only [rhsRests, List.mem_cons, List.mem_flatMap] at h
      rcases h with h | ⟨m, hm, hr⟩
      · exact ⟨[], by simp [h], Shapes.starNil⟩
      · obtain ⟨a1, h1, s1⟩ := ih x ts m hm
        obtain ⟨a2, h2, s2⟩ := ih (.star x) m r hr
        refine ⟨a1 ++ a2, by simp [h1, h2], ?_⟩
        rw [CTree.toTreeList_append]
        exact Shapes.starCons s1 s2
    | plus x =>
      simp only [rhsRests, List.mem_flatMap] at h
      obtain ⟨m, hm, hr⟩ := h
      obtain ⟨a1, h1, s1⟩ := ih x ts m hm
      obtain ⟨a2, h2, s2⟩ := ih (.star x) m r hr
      refine ⟨a1 ++ a2, by simp [h1, h2], ?_⟩
      rw [CTree.toTreeList_append]
      exact Shapes.plus s1 s2

end Kernel
