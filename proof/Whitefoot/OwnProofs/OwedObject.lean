module

public import Whitefoot.OwnProofs.FrozenFrames
public import Whitefoot.OwnProofs.OwedNoStore
public import Whitefoot.OwnProofs.OwedRelease

/-!
# Part L4, block E (#1633): the release of an object's root keeps the frame invariant

`PendingHeadOrigin` gives a queued release one of three origins; this file is
the first, a release of the root of an object (its shared state, its frozen
value or its one-word cell). `releaseOfObjectKeepsFrames` (#1631)
proves the agreement under the valuation of the machine before the step, from
the end of the object's life and `StateRootsHeld`, and of a frozen object
from no stored handle naming it (`FrozenFrames.frozen_unheld`). A release leaves every
strand's frames as they were (`release_keeps_frames`), so
`allAgree_of_valuedAt_kept` (#1632) moves the agreement to the machine after.
-/

@[expose] public section


namespace Kernel

/-- The root of an object whose release a strand owes first holds no
reference, and no frame reads it: the object's life has ended, no strand holds
it, and the frames select only the states their strands hold and the frozen
values stored handles name. -/
theorem ConsumeKeeps.object_unheld {C P Ty : Type} [Code C P] [DecidableEq Ty] (hO : ExitStackOrigins)
    (hS : StateRootsHeld) (hA : AwaitedStatesHeld) {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
    {st : Strand P} {walk : Owned → List ObjId} {tail : List Pending} (hreach : R.Reached m) (hend : m.ended = none)
    (run : R.AgreedRun m)
    (hst : m.strand? s = some st) {k : ObjKind} {o : ObjId}
    (hp : st.pending = Pending.release ⟨k.root o, []⟩ walk :: tail) :
    ConsumeKeeps.NoRef (k.root o) m.store ∧ ConsumeKeeps.RootUnheld R m s (k.root o) := by
  refine ⟨fun v hv =>
    StackOrder.object_owned hreach (show m.store.get? ⟨k.root o, []⟩ = some v from hv), ?_⟩
  cases k with
  | shared =>
    refine ConsumeKeeps.rootUnheld_state hO hS hA hreach hend ?_
    intro t st' hst' hh
    have hmemst : st ∈ m.strands := List.mem_of_find?_eq_some hst
    have hended := ExitHistory.pendingObjectsEnded hreach st hmemst
      (⟨ObjKind.root .shared o, []⟩ : Place) walk .shared o (by rw [hp]; exact List.mem_cons_self) rfl
    obtain ⟨b, hb, hdead⟩ := hended
    obtain ⟨ob, hob, hlive⟩ :=
      hreach.statementsLive st' (List.mem_of_find?_eq_some hst') o (Or.inl hh)
    rw [hb] at hob
    have := Option.some.inj hob
    subst this
    rw [hdead] at hlive
    cases hlive
  | frozen => exact FrozenFrames.frozen_unheld hreach run hend hst hp
  | word =>
    exact ConsumeKeeps.rootUnheld_inaccessible hO hreach hend (fun a h => h) (fun a n h => nomatch h)

/-- The release of the root of an object keeps every strand's frames in
agreement, under the valuation of the machine before the step: the object's
life has ended, no strand holds it, and the frames select only the states
their strands hold (`StateRootsHeld`). -/
def ReleaseOfObjectKeepsFrames : Prop :=
  ExitStackOrigins → StateRootsHeld → AwaitedStatesHeld →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (p : Place) (walk : Owned → List ObjId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release p walk :: tail →
    (∃ (k : ObjKind) (o : ObjId), p = ⟨k.root o, []⟩) → (R.valuedAt m).AllAgree m'

theorem releaseOfObjectKeepsFrames : ReleaseOfObjectKeepsFrames := by
  intro hO hS hA C P Ty _ _ R m m' s st p walk tail hfrom hp ⟨k, o, hpo⟩
  have hfrom' := hfrom
  obtain ⟨hreach, _, hst, hstep, _⟩ := hfrom
  obtain ⟨n, e, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  subst hpo
  obtain ⟨hnr, hu⟩ := ConsumeKeeps.object_unheld hO hS hA hreach hend hfrom'.2.2.2.2.2.1 hst hp
  exact ConsumeKeeps.allAgree_release hfrom' hp hnr (fun h => absurd rfl h) hu (FrozenFrames.step_kept hfrom')

/-- Block E (#1633): a step a strand owes whose queue begins with the release of
an object's root keeps the invariant. It is `OwedStepAgrees` for such a head,
under `ExitStackOrigins`, `StateRootsHeld` and `AwaitedStatesHeld`. -/
def OwedObjectReleaseAgrees : Prop :=
  ExitStackOrigins → StateRootsHeld → AwaitedStatesHeld →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (p : Place) (walk : Owned → List ObjId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release p walk :: tail →
    (∃ (k : ObjKind) (o : ObjId), p = ⟨k.root o, []⟩) → R.AllAgree m'

theorem owedObjectReleaseAgrees : OwedObjectReleaseAgrees := by
  intro hO hS hA C P Ty _ _ R m m' s st p walk tail hfrom hp hobj
  exact allAgree_of_valuedAt_kept hfrom (release_keeps_frames hfrom hp)
    (releaseOfObjectKeepsFrames hO hS hA C P Ty R m m' s st p walk tail hfrom hp hobj)

end Kernel
