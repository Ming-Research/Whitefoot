module

public import Whitefoot.OwnProofs.OwedNoStore
public import Whitefoot.OwnProofs.OwedRelease

/-!
# Part L4, block E (#1633): the release of an object's root keeps the frame invariant

`PendingHeadOrigin` gives a queued release one of three origins; this file is
the first, a release of the root of an object (its shared state, its frozen
value or its one-word cell). `ConsumeKeeps.releaseOfObjectKeepsFrames` (#1631)
proves the agreement under the valuation of the machine before the step, from
the end of the object's life and `StateRootsHeld`. A release leaves every
strand's frames as they were (`release_keeps_frames`), so
`allAgree_of_valuedAt_kept` (#1632) moves the agreement to the machine after.
-/

@[expose] public section


namespace Kernel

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
