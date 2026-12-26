import Whitefoot.OwnProofs.ConsumeKeeps
import Whitefoot.OwnProofs.ExitFacts
import Whitefoot.OwnProofs.RowNext

/-!
# Part L4, block E (#1632): the owed step that changes no store keeps the frame invariant

`ConsumeKeeps.lean` (#1631) proves, for each step a strand owes, that every
strand's frames agree after it *under the valuation of the machine before the
step* (`Realized.valuedAt`). `OwedStepAgrees` concludes `R.AllAgree m'`, under
`R.val` at each machine, so a user of #1631's statements must move every frame
of the conclusion to the next machine's valuation.

`allAgree_of_valuedAt_kept` does that once, for a step that leaves every
strand's frames as they were: the first frame of a strand by
`CapturesKept` (`frameAgreesAt_of_valued`), the frames that wait by the
same (`suspendedAgree_after`). Every step a strand owes (a release, an end of
life or a drop) leaves every strand's frame list as it was, so the lemma
serves every head, not only the one below.

`OwedEndOfLifeAgrees` is the one head that changes no store: the end of an
object's life, which `PendingHeadOrigin` gives no receiver. It has
`OwedStepAgrees`' quantifiers and conclusion for that head. It takes no
premise of an earlier machine beyond `StepFrom`'s own `AllAgree m`. The
release of a place, the discarded result and the retirement of an activation
(`Pending.drop`) change the store and are not this head.
-/

namespace Kernel

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A step of a realized run that leaves every strand's frames as they were
carries agreement under the valuation of the machine the step starts from to
agreement under the next machine's own: the first frame of each strand by
`frameAgreesAt_of_valued`, the frames that wait by `suspendedAgree_after`
(`CapturesKept`). The strand's queue is not read: the places it owes are those
of the hypothesis. -/
theorem allAgree_of_valuedAt_kept {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
    {st : Strand P} (hfrom : R.StepFrom m s st m')
    (hsame : ∀ t st', m'.strand? t = some st' →
      ∃ st0, m.strand? t = some st0 ∧ st'.frames = st0.frames)
    (h : (R.valuedAt m).AllAgree m') : R.AllAgree m' := by
  obtain ⟨hreach, _, _, _, _, _, _, hstep⟩ := hfrom
  obtain ⟨hrec, hall⟩ := h
  refine ⟨hrec, fun hne t st' hst' => ?_⟩
  obtain ⟨st0, hst0, hfr⟩ := hsame t st' hst'
  have hag := hall hne t st' hst'
  cases hfr' : st'.frames with
  | nil => simp [SeqRun.StackAgrees]
  | cons f' rest =>
    rw [hfr'] at hag
    have hfr0 : st0.frames = f' :: rest := hfr.symm.trans hfr'
    simp only [SeqRun.StackAgrees] at hag ⊢
    obtain ⟨⟨fn, j, b, a, hn, hb, ha, hf⟩, hsus⟩ := hag
    refine ⟨?_, ?_⟩
    · exact frameAgreesAt_of_valued hreach.1 hreach.2.2.1 hstep hst0 hfr0 hst' hfr' rfl hn hb ha hf
    · exact (suspendedAgree_after hreach.1 hreach.2.2.1 hstep hst0 hfr0 hst' hfr' (f' :: rest) st'.awaited).mp hsus

end

/-- Block E (#1632): the end of an object's life, the one step a strand owes
that changes no store, keeps the invariant. It is `OwedStepAgrees` for a queue
whose head is an end of life; `PendingHeadOrigin` gives it no receiver. -/
def OwedEndOfLifeAgrees : Prop :=
  PendingHeadOrigin →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P),
    R.StepFrom m s st m' →
    (∃ (o : ObjId) (r : Option Place) (tail : List Pending), st.pending = Pending.endOfLife o r :: tail) →
    R.AllAgree m'

theorem owedEndOfLifeAgrees : OwedEndOfLifeAgrees := by
  intro hH C P Ty _ _ R m m' s st hfrom ⟨o, r, tail, hp⟩
  have hfrom' := hfrom
  obtain ⟨hreach, _, hst, hstep, _⟩ := hfrom
  obtain ⟨n, e, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, _⟩ := stepStrand_next_shape hs
  have hr : r = none := hH C P Ty R m s st (Pending.endOfLife o r) tail hreach hend hst hp
  subst hr
  refine allAgree_of_valuedAt_kept hfrom' ?_ (ConsumeKeeps.allAgree_endOfLife hfrom' hp)
  obtain ⟨m1, pend, hlife, hm'⟩ := ConsumeKeeps.endOfLife_step_shape hstep hst hp
  obtain ⟨hext, _, _, _⟩ := ConsumeKeeps.endOfLife_shape hlife
  have hX : ({ st with steps := st.steps + 1, pending := pend ++ tail } : Strand P).id = s :=
    (by show st.id = s; exact strand?_id hst)
  intro t st' hst'
  obtain ⟨a, hma, hst''⟩ :=
    ConsumeKeeps.strand?_replace hX hext.strands (by rw [hm'] at hst'; exact hst')
  by_cases hts : t = s
  · rw [ite_eq_left hts] at hst''
    exact ⟨st, by rw [hts]; exact hst, by rw [hst'']⟩
  · rw [ite_eq_right hts] at hst''
    exact ⟨a, hma, by rw [hst'']⟩

end Kernel
