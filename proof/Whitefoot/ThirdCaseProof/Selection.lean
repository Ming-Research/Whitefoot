module

public import Whitefoot.Modules.Composition

@[expose] public section

namespace Kernel.Modules

private theorem findNone {α : Type} {f g : α → Option Rejection}
    (same : ∀ a, f a = none → g a = none) (xs : List α)
    (h : xs.findSome? f = none) : xs.findSome? g = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hx : f x with
    | some r => simp [List.findSome?, hx] at h
    | none =>
      simp only [List.findSome?, hx, same x hx] at h ⊢
      exact ih h

private theorem unitNone {s t : Select} (same : ∀ xs, s xs = none → t xs = none)
    {pr : Params} {others : List ModuleJudgment} {p : Program} {ms : List ModId}
    {front : List (Stage × Rejection)} (h : unitVerdicts pr s others p ms front = none) :
    unitVerdicts pr t others p ms front = none := by
  unfold unitVerdicts at h ⊢
  dsimp only at h ⊢
  split at h
  · contradiction
  rename_i quiet
  rw [same _ quiet]
  exact findNone (fun _ => same _) _ h

private theorem transfer {α : Type} {s t : Select} (same : ∀ xs, s xs = none → t xs = none)
    {pr : Params} {fuel : Nat} {others : List ModuleJudgment} {ic : InstanceChecks α}
    {supplied : DeclRef → Bool} {p : Program} {selected : Option DeclRef}
    (h : check pr fuel s others ic supplied p selected = .accept) :
    check pr fuel t others ic supplied p selected = .accept := by
  unfold check at h ⊢
  cases hu : boundUnit p <;> rw [hu] at h <;> try contradiction
  dsimp only at h ⊢
  split at h <;> try contradiction
  rename_i own
  rw [unitNone same own]
  cases he : namedEntries p with
  | nil => rfl
  | cons e es =>
    rw [he] at h
    simp only [composeEntries] at h ⊢
    split at h <;> try contradiction
    rename_i allQuiet
    rw [unitNone same allQuiet]
    dsimp only at h ⊢
    split at h
    · rename_i ended
      split at h <;> try contradiction
      rename_i doneQuiet
      simp only [ended, ite_true, same _ doneQuiet]
    · contradiction

/-- The choice of which rejection to report cannot affect acceptance. -/
theorem check_accept_iff {α : Type} {s t : Select} (same : ∀ xs, s xs = none ↔ t xs = none)
    (pr : Params) (fuel : Nat) (others : List ModuleJudgment) (ic : InstanceChecks α)
    (supplied : DeclRef → Bool) (p : Program) (selected : Option DeclRef := none) :
    check pr fuel s others ic supplied p selected = .accept ↔
    check pr fuel t others ic supplied p selected = .accept :=
  ⟨transfer (fun xs => (same xs).mp), transfer (fun xs => (same xs).mpr)⟩

end Kernel.Modules
