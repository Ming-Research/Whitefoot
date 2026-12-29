import Whitefoot.OwnProofs.RowBinding

/-! # Carrying the executed reference choices through ordinary joins -/

namespace Kernel.CaptureArrival

variable {Ty : Type} [DecidableEq Ty]

/-- An ordinary join keeps the actual incoming candidate without shortening. -/
private def FromJoin (incoming : List (Holder Ty)) (x : Holder Ty) : Prop :=
  ∃ y ∈ incoming, y.name = x.name ∧ y.invalid = none ∧ y.targets ⊆ x.targets

private theorem fromJoinPair {left right : List (Holder Ty)} {x : Holder Ty}
    (h : FromJoin (joinHolders left right) x) : FromJoin left x ∧ FromJoin right x := by
  obtain ⟨g, gm, name, valid, keeps⟩ := h
  rcases List.mem_append.mp gm with gm | gm
  · obtain ⟨a, am, eq⟩ := List.mem_map.mp gm
    cases found : right.find? (·.name == a.name) with
    | none =>
      simp only [found] at eq
      subst g
      exact (Joins.unbound_invalid a valid).elim
    | some b =>
      simp only [found] at eq
      subst g
      have bn : b.name = a.name := by simpa using List.find?_some found
      have both : a.invalid = none ∧ b.invalid = none := by
        cases av : a.invalid <;> simp [mergeHolder, av] at valid ⊢
        exact valid
      exact ⟨⟨a, am, name, both.1, fun _ mem =>
        keeps (List.mem_eraseDups.mpr (List.mem_append.mpr (.inl mem)))⟩,
        ⟨b, List.mem_of_find?_eq_some found, bn.trans name, both.2, fun _ mem =>
          keeps (List.mem_eraseDups.mpr (List.mem_append.mpr (.inr mem)))⟩⟩
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp gm
    exact (Joins.unbound_invalid a valid).elim

theorem from_join {edges : List (List (Holder Ty))} {picked : List (Holder Ty)} {x : Holder Ty}
    (predecessor : picked ∈ edges) (mem : x ∈ joinEdges edges) (valid : x.invalid = none) :
    ∃ y ∈ picked, y.name = x.name ∧ y.invalid = none ∧ y.targets ⊆ x.targets := by
  cases edges with
  | nil => simp at predecessor
  | cons first rest =>
    have h : FromJoin (rest.foldl joinHolders first) x := ⟨x, mem, rfl, valid, fun _ m => m⟩
    have all := Joins.fold_back (FromJoin · x) (FromJoin · x) (fun _ _ => fromJoinPair) h
    exact (List.mem_cons.mp predecessor).elim (fun eq => eq.symm ▸ all.1) (all.2 picked)

end Kernel.CaptureArrival
