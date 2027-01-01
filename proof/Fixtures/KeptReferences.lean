import Whitefoot.OwnProofs.KeptReferences

/-! # Which references may be kept after an iteration

A store with an array `a`, and a reference `r` to an element that a finished
iteration left, with the name of an owner `b` whose scope ended. -/

namespace Kernel.InOrder.KeptReferences

def root (x : String) : Root := .binding ([], 0) x
def element : Held := .ref ⟨root "a", [0]⟩
def now : Store := { roots := [(root "a", .owned (.fullArray [.int 64 false 1]))], acts := [([], 0)] }
def kept : Kept := ⟨[(root "r", element)], [root "r", root "b"]⟩
def scope (r : Root) : Prop := r = root "a"

theorem stands : kept.Stands now scope where
  distinct := by decide
  over := by decide
  unheld := by decide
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

/-- The name of the owner stays among the ended ones. -/
example : (kept.after (now.setRoot (root "r") (some element))).ended = [root "b"] := by decide

/-- A binding of the iteration whose scope ended and which holds nothing after
it is among the ended names, whether a reference or not. -/
example :
    let k := Kept.finish {} ([], 0) [root "r", root "b"] (now.setRoot (root "r") (some element)) now
    k.roots = kept.roots ∧ k.ended = kept.ended := by decide

/-- A reference kept with its scope open would end it a second time. -/
example : ¬ (⟨[(root "r", element)], []⟩ : Kept).Stands now scope :=
  fun h => nomatch h.over _ List.mem_cons_self

/-- The reference goes with its activation. -/
example : (kept.after (now.dropActivation ([], 0))).roots = [] := by decide

/-- A name still in scope is not kept. -/
example : ¬ kept.Stands now fun _ => True := fun h => h.unscoped _ List.mem_cons_self trivial

/-- Nor is one that a reference in scope still points to. -/
example : ¬ kept.Stands (now.setRoot (root "q") (some (.ref ⟨root "r", []⟩))) fun r => r = root "q" :=
  fun h => h.unpointed _ List.mem_cons_self (root "q") (.ref ⟨root "r", []⟩) rfl (by decide) ⟨root "r", []⟩
    List.mem_cons_self rfl

/-- Nor is an owner, whose release has work to do. -/
example : ¬ (⟨[(root "r", .owned (.int 64 false 1))], [root "r"]⟩ : Kept).Stands now scope :=
  fun h => nomatch h.reference _ List.mem_cons_self

/-- An owner an iteration takes away with it is not among the kept. -/
example : Kept.left ([], 0) (now.setRoot (root "r") (some (.owned (.int 64 false 1)))) now = [] := by decide

/-- The order of the lists is no part of what a machine carries: a reference
bound after `a` comes before it in the machine's own list. -/
example : (now.setRoot (root "r") (some element)).roots ≠ (kept.store now).roots ∧
    (now.setRoot (root "r") (some element)).roots.Perm (kept.store now).roots := by decide

end Kernel.InOrder.KeptReferences
