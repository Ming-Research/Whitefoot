import Whitefoot.OwnProofs.ConsumeKeeps

/-!
# Part L4, block E (#1633): a release a strand owes, under the next machine's valuation

`ConsumeKeeps.allAgree_release` (#1631) proves that a release keeps every
strand's frames in agreement under the valuation of the machine before the step
(`Realized.valuedAt`). `OwedStepAgrees` concludes `R.AllAgree m'`, under `R.val`
at each machine. A release changes no strand's frame list, so the valuation can
be moved from the machine before the step to the one after it: the first frame
of a strand by `CapturesKept` and the frames that wait by `suspendedAgree_after`.
That conversion is written once, for a step that leaves every strand's frames as
they were (#1632's `allAgree_of_valuedAt_kept`); the lemmas here supply what it
needs of a release of any place, the release of an object's root (`OwedObject`)
and of a binding alike:

* `release_keeps_frames`: every strand of the machine after a release has the
  frames it had before it;
* `allAgree_release_now`: a release that keeps frames agreeing under the
  valuation of the machine before the step keeps them agreeing under the one
  after it, given the conversion at that step as `hconv`.
-/

namespace Kernel

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A release leaves the frames of every strand as they were: the strand that
acts keeps its stack and only its queue and step count change (new work from
handle ends comes before the tail), and the other strands are as they were. -/
theorem release_keeps_frames {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = Pending.release p walk :: tail) :
    ∀ t st', m'.strand? t = some st' → ∃ st0, m.strand? t = some st0 ∧ st'.frames = st0.frames := by
  obtain ⟨_, _, hst, hstep, _⟩ := hfrom
  obtain ⟨m1, pend, e, hrelease, hm'⟩ := ConsumeKeeps.release_step_shape hstep hst hp
  obtain ⟨store, _, hext, _⟩ := ConsumeKeeps.release_shape hrelease
  have hsm : m1.strands = m.strands := hext.strands
  have hX : ({ st with steps := st.steps + 1, pending := pend ++ tail } : Strand P).id = s :=
    (by show st.id = s; exact strand?_id hst)
  intro t st' hst'
  obtain ⟨a, hma, hst''⟩ :=
    ConsumeKeeps.strand?_replace hX hsm (by rw [hm'] at hst'; exact hst')
  by_cases hts : t = s
  · rw [ite_eq_left hts] at hst''
    exact ⟨st, by rw [hts]; exact hst, by subst hst''; rfl⟩
  · rw [ite_eq_right hts] at hst''
    exact ⟨a, hma, by subst hst''; rfl⟩

/-- A release keeps every strand's frames in agreement under the valuation of
the machine after the step, when no frame reads the place it consumes
(`NoRef`, `RootUnheld`, and for a part another release under the same root,
as in `ConsumeKeeps.allAgree_release`). `hconv` is the conversion from the
valuation of the machine before the step to the one after it, at this step. -/
theorem allAgree_release_now {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {p : Place} {walk : Owned → List ObjId} {tail : List Pending}
    (hfrom : R.StepFrom m s st m') (hp : st.pending = Pending.release p walk :: tail)
    (hnr : ConsumeKeeps.NoRef p.root m.store)
    (hpart : p.path ≠ [] → ∃ q ∈ pendingPlaces tail, q.root = p.root)
    (hu : ConsumeKeeps.RootUnheld R m s p.root)
    (hconv : (∀ t st', m'.strand? t = some st' →
        ∃ st0, m.strand? t = some st0 ∧ st'.frames = st0.frames) →
      (R.valuedAt m).AllAgree m' → R.AllAgree m') :
    R.AllAgree m' :=
  hconv (release_keeps_frames hfrom hp) (ConsumeKeeps.allAgree_release hfrom hp hnr hpart hu)

end

end Kernel
