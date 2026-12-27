import Whitefoot.OwnProofs.ExitHistory
import Whitefoot.OwnProofs.OwedBinding
import Whitefoot.OwnProofs.OwedDelivery
import Whitefoot.OwnProofs.OwedNoStore
import Whitefoot.OwnProofs.OwedObject
import Whitefoot.OwnProofs.OwedRetire
import Whitefoot.OwnProofs.ReferenceNames
import Whitefoot.OwnProofs.StateHeld

/-!
# Part L4, block E (#1072, #1630): the steps a strand owes keep the frame invariant

`PendingHeadOrigin` says what the head of a nonempty queue is, and each case
has its own statement:

* the end of an object's life, which changes no store (`OwedNoStore.lean`), or
  delivers the object's state to a close's binding (`OwedDelivery.lean`);
* the release of the root of an object whose life has ended (`OwedObject.lean`);
* the release of a binding of the running frame, or of a part of one
  (`OwedBinding.lean`), which holds no reference (`ReferenceNames.lean`);
* the release of a result no binding receives, and the retirement of the
  strand's last activation, both with no frame left (`OwedRetire.lean`).

`owedStepAgrees_of_stateRootsHeld` puts them together, and `owedStepAgrees`
gives it the premise `StateRootsHeld`, which `StateHeld.lean` proves. The
premise is needed because `ExitFacts.accessible` lets a reference be
formed through a statement's binding to an object's state, so a frame may
select a state a release then consumes, unless a frame selects only states its
strand holds.
-/

namespace Kernel

/-- Block E (#1072, #1630): `OwedStepAgrees`, where every frame selects only
states its strand holds. -/
theorem owedStepAgrees_of_stateRootsHeld : StateRootsHeld → OwedStepAgrees := by
  intro hS C P Ty _ _ R m m' s st hfrom due
  obtain ⟨reach, _, hst, hstep, _⟩ := id hfrom
  obtain ⟨_, _, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  cases hp : st.pending with
  | nil => exact absurd hp due
  | cons head tail =>
    have origin := pendingHeadOrigin C P Ty R m s st head tail reach hend hst hp
    cases head with
    | endOfLife o r =>
      cases r with
      | none => exact owedEndOfLifeAgrees hfrom hp
      | some d => exact Delivery.delivery_agrees hfrom hp
    | release p walk =>
      rcases origin with hobj | ⟨f, callers, hfr, hbr⟩ | ⟨a, hnil, ha, rfl, _⟩
      · exact owedObjectReleaseAgrees exitStackOrigins hS awaitedStatesHeld C P Ty R m m' s st p walk tail hfrom hp hobj
      · obtain ⟨x, root, _⟩ := hbr
        exact owedBindingStepAgrees exitStackOrigins wholeBindingReleaseHoldsNoRef C P Ty R m m' s st f callers
          p walk tail hfrom hp hfr ⟨f.act, x, root⟩
      · exact owedDiscardAgrees hS C P Ty R m m' s st a walk tail hfrom hp hnil ha
    | drop a =>
      obtain ⟨hnil, ha, _⟩ := origin
      exact owedDropAgrees hS C P Ty R m m' s st a tail hfrom hp hnil ha

/-- Block E (#1072, #1630): every step a strand owes keeps the frame
invariant. -/
theorem owedStepAgrees : OwedStepAgrees :=
  owedStepAgrees_of_stateRootsHeld stateRootsHeld

end Kernel
