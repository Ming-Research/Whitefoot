module

public import Whitefoot.ConcurrencyProof.ChildEventsFine

/-! # The events of a control (#1600)

The events a control appends make no access at a frozen value's or a word's
root but the write that creates an object, which the origin of the creating
frame names (`controlFine`, from `ReplaySides.controlEvents`). The steps a
strand owes append none but the consumption of a release
(`ChildEvents.pendingRun`, `ChildQueue.lean`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's replay proofs.
-/

@[expose] public section


namespace Kernel
namespace ChildEvents

open ReplaySides

variable {C P Q : Type}

section Steps

variable {z : StrandId} {env' : Env} {m u : Machine P} {t : Strand P} {f : Frame P}
  {fs : List (Frame P)} {accs : List Access} {eff e : List Effect}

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

end Steps

end ChildEvents
end Kernel
