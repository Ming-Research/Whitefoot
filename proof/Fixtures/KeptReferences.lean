import Whitefoot.OwnProofs.KeptSteps

/-! # Which references may be kept after an iteration

A store with an array `a`, and a reference `r` to an element that a finished
iteration left, with the name of an owner `b` whose scope ended. -/

namespace Kernel.InOrder.KeptReferences

def root (x : String) : Root := .binding ([], 0) x
def element : Held := .ref ⟨root "a", [0]⟩
def now : Store := { roots := [(root "a", .owned (.fullArray [.int 64 false 1]))], acts := [([], 0)] }
def kept : Kept := ⟨[(root "r", element)], [root "r", root "b"]⟩
def scope (r : Root) : Prop := r = root "a"

theorem stands : kept.Stands now where
  distinct := by decide
  over := by decide
  unheld := by decide
  exist := by decide
  reference := by decide
  uncopied := by
    intro x mem act i same
    cases List.mem_singleton.mp mem
    have names : ("r" : String) = "%copy" ++ toString i := (Root.binding.inj same).2
    have first := congrArg (fun s : String => s.toList.head?) names
    simp at first

theorem unreached : kept.Unreached now scope where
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

/-- The write that binds the name again. -/
def rebind : List EvKind := EvKind.ofWrite { kind := .write, place := ⟨root "r", []⟩ } ⟨root "r", []⟩ element

/-- The step that binds the name again keeps the new reference alone. -/
example : (KeptSteps.less kept rebind).roots = [] := by decide

/-- The name of the owner stays among the ended ones. -/
example : (KeptSteps.less kept rebind).ended = [root "b"] := by decide

/-- What a row leaves in a store, or that it is no step there. -/
def leaves (row : Row Nat) (s : Store) : Option (List (Root × Held)) :=
  match execRow {} row s [] with
  | .ok t _ _ => some t.roots
  | .stuck _ => none

/-- A row that binds the name again leaves the same store with the reference
beside as without it. A row that reads the name is no step without the reference
and is one with it, so the two are compared only where the first goes on. -/
def binds : Row Nat := .write ⟨root "r", []⟩ element (.finish (.goto 1))
def reads : Row Nat := .read ⟨root "r", []⟩ fun _ => .finish (.goto 1)

#guard (leaves binds now).isSome && leaves binds (kept.store now) == leaves binds now
#guard (leaves reads now).isNone && (leaves reads (kept.store now)).isSome

/-- A binding of the iteration whose scope ended and which holds nothing after
it is among the ended names, whether a reference or not. -/
example :
    let k := Kept.finish {} ([], 0) [root "r", root "b"] (now.setRoot (root "r") (some element)) now
    k.roots = kept.roots ∧ k.ended = kept.ended := by decide

/-- A reference kept with its scope open would end it a second time. -/
example : ¬ (⟨[(root "r", element)], []⟩ : Kept).Stands now :=
  fun h => nomatch h.over _ List.mem_cons_self

/-- The reference goes with its activation. -/
example : (KeptSteps.off kept ([], 0)).roots = [] ∧ (KeptSteps.off kept ([], 1)).roots = kept.roots := by decide

/-- A name still in scope is not out of reach. -/
example : ¬ kept.Unreached now fun _ => True := fun h => h.unscoped _ List.mem_cons_self trivial

/-- Nor is one that a reference in scope still points to. -/
example : ¬ kept.Unreached (now.setRoot (root "q") (some (.ref ⟨root "r", []⟩))) fun r => r = root "q" :=
  fun h => h.unpointed _ List.mem_cons_self (root "q") (.ref ⟨root "r", []⟩) rfl (by decide) ⟨root "r", []⟩
    List.mem_cons_self rfl

/-- An owner is not kept, whose release has work to do. -/
example : ¬ (⟨[(root "r", .owned (.int 64 false 1))], [root "r"]⟩ : Kept).Stands now :=
  fun h => nomatch h.reference _ List.mem_cons_self

/-- Nor is one under the name of a member's copy, which a join asks whether it
holds a value. -/
example : ¬ (⟨[((copyPlace ([], 0) 1).root, element)], [(copyPlace ([], 0) 1).root]⟩ : Kept).Stands now :=
  fun h => h.uncopied _ List.mem_cons_self ([], 0) 1 rfl

/-- An owner an iteration takes away with it is not among the kept. -/
example : Kept.left ([], 0) (now.setRoot (root "r") (some (.owned (.int 64 false 1)))) now = [] := by decide

/-- The order of the lists is no part of what a machine carries: a reference
bound after `a` comes before it in the machine's own list. -/
example : (now.setRoot (root "r") (some element)).roots ≠ (kept.store now).roots ∧
    (now.setRoot (root "r") (some element)).roots.Perm (kept.store now).roots := by decide

end Kernel.InOrder.KeptReferences
