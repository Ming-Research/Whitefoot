import Whitefoot.DescribeProof.MemberTargets
import Whitefoot.MemberRowsProof

/-!
# References written by a member

A member maps a value it writes and each argument it passes through
`held`. In particular a place rooted in its own activation after the map
can only be a name that the member keeps there.
-/

namespace Kernel.DescribeProof.MemberStacks

open FrameReach

variable {w : MemberAt} {a : ActId} {r : StrandReach} {s t : Store} {acc es : List RowEvent}
  {ctl : Control SourcePt}

def FixedTargets (w : MemberAt) (a : ActId) (v : Held) : Prop :=
  ∀ p ∈ v.places, ∀ n, p.root = .binding a n → w.home a n = a

theorem mapped (w : MemberAt) (a : ActId) (v : Held) : FixedTargets w a (w.held a v) := by
  intro p hp n root
  obtain ⟨q, _, rfl⟩ := w.held_places a hp
  unfold MemberAt.place at root
  cases eq : q.root with
  | binding b i =>
    by_cases same : b = a
    · subst b
      simp [eq] at root
      exact root.2 ▸ root.1
    · simp [eq, same] at root
      exact absurd root.1 same
  | _ => simp [eq] at root

theorem writes {row : Row SourcePt} (ran : execRow r (w.row a row) s acc = .ok t es ctl) :
    Quiet (FixedTargets w a) s t ∧ ∀ v ∈ ctl.passes, FixedTargets w a v := by
  induction row generalizing s acc with
  | read p k ih =>
    simp only [MemberAt.row, execRow] at ran
    split at ran
    · exact ih _ ran
    · cases ran
  | consume p k mark ih =>
    simp only [MemberAt.row, execRow] at ran
    split at ran
    · rename_i v u _ _ put
      obtain ⟨quiet, passes⟩ := ih v ran
      exact ⟨Quiet.trans (.put put (by intro _ eq; cases eq)) quiet, passes⟩
    · cases ran
  | write p v next ih =>
    simp only [MemberAt.row, execRow] at ran
    split at ran
    · rename_i u _ put
      obtain ⟨quiet, passes⟩ := ih ran
      exact ⟨Quiet.trans (.put put (by intro _ eq _; cases eq; exact mapped w a v)) quiet, passes⟩
    · cases ran
  | claim p update k ih =>
    simp only [MemberAt.row, execRow] at ran
    split at ran
    · rename_i old _ _
      cases eq : update old with
      | none =>
        simp only [eq, Option.map_none] at ran
        exact ih old ran
      | some v =>
        simp only [eq, Option.map_some] at ran
        split at ran
        · rename_i u put
          obtain ⟨quiet, passes⟩ := ih old ran
          exact ⟨Quiet.trans (.put put (by intro _ e _; cases e; exact mapped w a v)) quiet, passes⟩
        · cases ran
    · cases ran
  | outside => cases ran
  | finish c =>
    have done : ∀ d : Control SourcePt, execRow r (.finish (w.control a d)) s acc = .ok t es ctl →
        Quiet (FixedTargets w a) s t ∧ ∀ v ∈ ctl.passes, FixedTargets w a v := by
      intro d eq
      simp only [execRow] at eq
      cases eq
      refine ⟨.refl, ?_⟩
      intro v hv
      obtain ⟨u, _, rfl⟩ := w.passes_moved a d v hv
      exact mapped w a u
    apply done c
    cases c <;> first | exact ran | cases ran

theorem handed {ns : List String} (h : Loop.Handed w a ns s t) :
    ∀ q v, t.root? q = some v → ∃ p, s.root? p = some v := by
  induction h with
  | done => exact fun q _ found => ⟨q, found⟩
  | skip _ _ _ ih => exact ih
  | @put n ns s t v get _ _ ih =>
    intro q u found
    obtain ⟨p, hp⟩ := ih q u found
    by_cases eq : p = .binding (w.owner a n) n
    · subst p
      rw [Store.root?_setRoot_self] at hp
      cases hp
      exact ⟨.binding a n, get⟩
    · rw [Store.root?_setRoot_other _ _ eq] at hp
      exact ⟨p, hp⟩

#print axioms writes
#print axioms handed

end Kernel.DescribeProof.MemberStacks
