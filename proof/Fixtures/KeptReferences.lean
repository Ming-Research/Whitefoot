import Whitefoot.OwnProofs.KeptReferences

/-! # Which references may be kept after an iteration

A store with an array `a`, and a reference `r` to an element that a finished
iteration left. -/

namespace Kernel.InOrder.KeptReferences

def root (x : String) : Root := .binding ([], 0) x
def element : Held := .ref ⟨root "a", [0]⟩
def now : Store := { roots := [(root "a", .owned (.fullArray [.int 64 false 1]))], acts := [([], 0)] }
def kept : Kept := ⟨[(root "r", element)]⟩
def scope (r : Root) : Prop := r = root "a"

theorem stands : kept.Stands now scope where
  finished := by decide
  exist := by decide
  reference := by decide
  unscoped := by
    intro x mem
    cases List.mem_singleton.mp mem
    exact (by decide : root "r" ≠ root "a")
  unpointed := by
    intro x mem r h in_ value
    cases in_
    have owned : h = .owned (.fullArray [.int 64 false 1]) := (Option.some.inj value).symm
    subst owned
    intro q at_
    cases at_

/-- The step that binds the name again keeps the new reference alone. -/
example : (kept.after (now.setRoot (root "r") (some element))).roots = [] := by decide

/-- The reference goes with its activation. -/
example : (kept.after (now.dropActivation ([], 0))).roots = [] := by decide

/-- A name still in scope is not kept. -/
example : ¬ kept.Stands now fun _ => True := fun h => h.unscoped _ List.mem_cons_self trivial

/-- Nor is one that a reference in scope still points to. -/
example : ¬ kept.Stands (now.setRoot (root "q") (some (.ref ⟨root "r", []⟩))) fun r => r = root "q" :=
  fun h => h.unpointed _ List.mem_cons_self (root "q") (.ref ⟨root "r", []⟩) rfl (by decide) ⟨root "r", []⟩
    List.mem_cons_self rfl

/-- Nor is an owner, whose release has work to do. -/
example : ¬ (⟨[(root "r", .owned (.int 64 false 1))]⟩ : Kept).Stands now scope :=
  fun h => nomatch h.reference _ List.mem_cons_self

/-- An owner an iteration takes away with it is not among the kept. -/
example : Kept.left ([], 0) (now.setRoot (root "r") (some (.owned (.int 64 false 1)))) now = [] := by decide

end Kernel.InOrder.KeptReferences
