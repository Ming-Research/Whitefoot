import Whitefoot.ConcurrencyProof.ChildEventsFine

/-! # The events of a control and a step a strand owes (#1600)

The events a control appends make no access at a frozen value's or a word's
root but the write that creates an object, which the origin of the creating
frame names (`controlFine`, from `ReplaySides.controlEvents`); the steps a strand owes append none but the consumption of a
release (`ChildQueue.lean`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

namespace Kernel
namespace ChildEvents

open ReplaySides

variable {C P Q : Type}

section Steps

variable {z : StrandId} {env' : Env} {m u : Machine P} {t : Strand P} {f : Frame P}
  {fs : List (Frame P)} {accs : List Access} {eff e : List Effect}

theorem fineNon (k : EvKind) (h : NonAcc k) : Fine z k := Fine.of_nonAcc h

theorem fineEnd (x : Machine P) (act : ActId) : ∀ k ∈ activationEnd x act, Fine z k :=
  fun k hk => Fine.of_nonAcc (activationEnd_nonAcc x act k hk)

/-- A control that does not wait and ends no atomic statement, in a frame
running in the subtree of `z`, appends no access at an object's root but the
write that creates an object born there. -/
theorem controlFine {ctl : Control P} (hz : z <+: f.origin) (calm : ctl.waits = false)
    (notEnd : ∀ next, ctl ≠ .atomicEnd next)
    (step : applyControl env' m t f fs ctl accs eff = .next u e) : Adds (Fine z) m u := by
  refine (controlEvents calm notEnd step).mono fun k made => ?_
  rcases made with still | ⟨a, rfl, acc⟩
  · exact Fine.of_nonAcc still.access
  · intro a' o e root
    cases e
    cases acc with
    | reached q adm =>
      have no := admitted_write_not_object (a := { kind := .write, place := t.reached q })
        rfl rfl adm (o := o)
      rcases root with h | h
      · exact absurd h no.1
      · exact absurd h no.2
    | created kind =>
      refine ⟨rfl, ?_⟩
      rcases root with h | h <;> cases kind <;> simp [ObjKind.root] at h <;> subst h <;> exact hz
    | discarded =>
      rcases root with h | h <;> simp [discardedResultPlace, Place.binding] at h

/-- A step a strand owes, of an end of life that no close receives or the
retirement of an activation, appends no access. -/
theorem pendingFine {owed : Pending} (noRecv : ∀ o r, owed = .endOfLife o r → r = none)
    (notRelease : ∀ p w, owed ≠ .release p w) {t' : Strand P}
    (step : pendingStep m t' owed = .next u e) : Adds (Fine z) m u := by
  have h := Adds.refl (R := Fine z) m
  cases owed with
  | release p w => exact (notRelease p w rfl).elim
  | endOfLife o r' =>
    simp only [pendingStep] at step
    split at step <;> try contradiction
    rename_i w qs run
    cases step
    have hr : r' = none := noRecv o r' rfl
    subst hr
    exact (addsLife (fun k hk => fineNon k hk) h run).set _
  | drop act =>
    simp only [pendingStep] at step
    split at step
    · cases step
    · cases step
      exact ((h.emit (fineEnd _ _)).dropOne _).set _

end Steps

end ChildEvents
end Kernel
