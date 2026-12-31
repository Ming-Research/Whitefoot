module

public import Whitefoot.OwnProofs.ConsumeKeeps

/-!
# Part L4, block E (#1633): a release a strand owes keeps every strand's frames

`ConsumeKeeps.allAgree_release` (#1631) proves that a release keeps every
strand's frames in agreement under the valuation of the machine before the step
(`Realized.valuedAt`). `OwedStepAgrees` concludes `R.AllAgree m'`, under `R.val`
at each machine. #1632's `allAgree_of_valuedAt_kept` moves the agreement to the
machine after a step that leaves every strand's frame list as it was;
`release_keeps_frames` says that a release does, whatever place it consumes:
the root of an object (`OwedObject`) or a binding (`OwedBinding`).
-/

@[expose] public section


namespace Kernel

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A release leaves the frames of every strand as they were: the strand that
acts keeps its stack and only its queue and step count change (new work from
handle ends comes before the tail), and the other strands are as they were. -/
theorem release_keeps_frames {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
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

end

end Kernel
