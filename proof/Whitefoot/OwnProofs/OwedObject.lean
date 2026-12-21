import Whitefoot.OwnProofs.OwedRelease

/-!
# Part L4, block E (#1633): the release of an object's root keeps the frame invariant

`PendingHeadOrigin` gives a queued release one of three origins; this file is
the first, a release of the root of an object (its shared state, its frozen
value or its one-word cell). The object's life has ended
(`ExitHistory.pendingObjectsEnded`, #1605), so no strand holds it or has begun
on a statement that uses it (`StatementObjectsLive`, #1072), and
`StateRootsHeld` gives that no frame selects a state its strand does not hold;
a frozen value's root and a word's root are no root a frame can read
(`ExitFacts.accessible`). `ConsumeKeeps.releaseOfObjectKeepsFrames` (#1631)
proves the agreement under the valuation of the machine before the step; this
file moves it to the machine after, by `OwedRelease.allAgree_release_now`.

The conversion from one valuation to the other for a step that leaves every
frame list as it was is #1632's `allAgree_of_valuedAt_kept`. It is a premise of
the statement until that item merges, in the shape of that lemma's conclusion
(its step, its frame-list hypothesis, the agreement under the earlier
valuation).
-/

namespace Kernel

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- No frame reads the root of an object whose release a strand owes: the
object's life has ended, no strand holds it, and the frames select only the
states their strands hold. A frozen value's root and a word's root are not
accessible to a frame. -/
theorem rootUnheld_of_object {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P}
    {walk : Owned → List ObjId} {tail : List Pending} {k : ObjKind} {o : ObjId}
    (hO : ExitStackOrigins) (hS : StateRootsHeld) (hreach : R.Reached m) (hend : m.ended = none)
    (hst : m.strand? s = some st)
    (hp : st.pending = Pending.release ⟨k.root o, []⟩ walk :: tail) :
    ConsumeKeeps.RootUnheld R m s (k.root o) := by
  cases k with
  | shared =>
    refine ConsumeKeeps.rootUnheld_state hO hS hreach hend ?_
    intro t st' hst' hh
    have hmemst : st ∈ m.strands := List.mem_of_find?_eq_some hst
    have hended := ExitHistory.pendingObjectsEnded hreach st hmemst
      (⟨ObjKind.root .shared o, []⟩ : Place) walk .shared o (by rw [hp]; exact List.mem_cons_self) rfl
    obtain ⟨b, hb, hdead⟩ := hended
    obtain ⟨ob, hob, hlive⟩ :=
      statementObjectsLive_of_realizes hreach.1 m hreach.2.2.1 st' (List.mem_of_find?_eq_some hst') o (Or.inl hh)
    rw [hb] at hob
    have := Option.some.inj hob
    subst this
    rw [hdead] at hlive
    cases hlive
  | frozen =>
    exact ConsumeKeeps.rootUnheld_inaccessible hO hreach hend (fun a h => h) (fun a n h => nomatch h)
  | word =>
    exact ConsumeKeeps.rootUnheld_inaccessible hO hreach hend (fun a h => h) (fun a n h => nomatch h)

end

/-- Block E (#1633): a step a strand owes whose queue begins with the release of
an object's root keeps the invariant. It is `OwedStepAgrees` for such a head,
under the conversion that #1632 proves, `ExitStackOrigins` and `StateRootsHeld`. -/
def OwedObjectReleaseAgrees : Prop :=
  (∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
      (st : Strand P), R.StepFrom m s st m' →
      (∀ t st', m'.strand? t = some st' → ∃ st0, m.strand? t = some st0 ∧ st'.frames = st0.frames) →
      (R.valuedAt m).AllAgree m' → R.AllAgree m') →
  ExitStackOrigins → StateRootsHeld →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (p : Place) (walk : Owned → List ObjId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release p walk :: tail →
    (∃ (k : ObjKind) (o : ObjId), p = ⟨k.root o, []⟩) → R.AllAgree m'

theorem owedObjectReleaseAgrees : OwedObjectReleaseAgrees := by
  intro hconv hO hS C P Ty _ _ R m m' s st p walk tail hfrom hp ⟨k, o, hpo⟩
  have hfrom' := hfrom
  obtain ⟨hreach, _, hst, hstep, _⟩ := hfrom
  obtain ⟨_, _, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  subst hpo
  have hnr : ConsumeKeeps.NoRef (k.root o) m.store := by
    intro v hv
    exact StackOrder.object_owned hreach (show m.store.get? ⟨k.root o, []⟩ = some v from hv)
  have hpart : (⟨k.root o, []⟩ : Place).path ≠ [] →
      ∃ q ∈ pendingPlaces tail, q.root = (⟨k.root o, []⟩ : Place).root :=
    fun h => absurd rfl h
  exact allAgree_release_now hfrom' hp hnr hpart (rootUnheld_of_object hO hS hreach hend hst hp)
    (hconv C P Ty R m m' s st hfrom')

end Kernel
