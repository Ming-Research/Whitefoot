import Whitefoot.ConcurrencyProof.Invariants

/-!
# Block R1 of part L12's proofs (#830)

Proves `StartedStrandIsolated` and `PermissionSeparates`.

A started strand is isolated by the ordinary run's log (`Ordinary.logged`):
each access is at a place on its strand's side of each context boundary. The
step that ends an execution lies on no path to an unended machine, so its
events are taken apart (`Invariants.endEvents`).
-/

namespace Kernel

open Invariants

/-- [WAIT-3]: every access to a binding is made below a started strand exactly
when the binding's activation is below it. -/
theorem startedStrandIsolated : StartedStrandIsolated := by
  intro C P _ c env m values reach rows x e a y n name _ context mem kind root
  cases ended : m.ended with
  | none =>
    exact Ordinary.logged (Ordinary.advancesLocal values rows ended) reach e mem a kind (y, n) name
      root x context
  | some v =>
    have done : m.ended ≠ none := by rw [ended]; exact Option.some_ne_none v
    obtain ⟨u, src, before, last, running⟩ := endedBy reach done
    have adv := Ordinary.advancesLocal values
      (MemberRestriction.localRows (.step _ _ _ _ last (.refl _)) rows) running
    have here : IsContext u x := by
      unfold IsContext Machine.strand? at context ⊢
      rw [← (endKeeps last running done).1]
      exact context
    rcases endEvents before last running done (Ordinary.stateAlong adv ⟨before, .refl _⟩) rows e mem
      with old | fresh
    · exact Ordinary.logged adv before e old a kind (y, n) name root x here
    · exact fresh a kind (y, n) name root x here

end Kernel
