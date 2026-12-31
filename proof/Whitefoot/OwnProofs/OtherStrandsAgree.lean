module

public import Whitefoot.OwnProofs.OtherStrands
public import Whitefoot.OwnProofs.Owed

/-!
# A step keeps the other strands' stacks in agreement (#1514)

A step of a strand that owes nothing leaves what another strand reads as it
was and adds only events apart from it (`OtherStrands.step_quiet`), so the
other strand's frames agree as before. A step a strand owes keeps every frame
(`owedStepAgrees`).
-/

@[expose] public section


namespace Kernel

open StrandLocal in
/-- A step of a strand leaves every other strand of the machine as it was and
its frames in agreement. A strand's owed step keeps every frame
(`owedStepAgrees`). -/
theorem otherStrandsAgree : OtherStrandsAgree := by
  intro C P Ty _ _ R m m' s t st other hfrom going ne hother
  obtain ⟨reach, agree, found, step, _⟩ := id hfrom
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  have live := (stepStrand_next_shape next).1
  have kept : m'.strand? t = some other := by
    apply Classical.byContradiction
    intro changed
    have absent := ((reach.2.2.1.records (src := .strand s) step).1 t ne
      (by rw [hother]; exact changed)).1
    rw [hother] at absent
    cases absent
  refine ⟨kept, ?_⟩
  by_cases pending : st.pending = []
  · have old := agree.2 live t other hother
    cases frames : other.frames with
    | nil => exact True.intro
    | cons g rest =>
      have quiet := OtherStrands.step_quiet hfrom pending ne hother (by rw [frames]; simp)
      have ranges : rangesWellFormed m.store = true := by
        rw [frames] at old
        obtain ⟨⟨_, _, _, _, _, _, _, agrees⟩, _⟩ := old
        exact ExitOthers.rangesWellFormed_of_frameAgrees agrees
      obtain ⟨new, after, apart⟩ := quiet.events
      have same := reach.2.2.1.same_of_quiet (src := .strand s) step quiet
      rw [← frames]
      exact ExitOthers.stackAgrees_of_unread stateRootsHeld reach hfrom.carries live hfrom.goes hother kept rfl
        (FrozenFrames.still_step hfrom hother same.root) same ranges ((quiet.ranges ranges).trans ranges.symm)
        ⟨new, [], by rw [after]; simp, fun e he => (apart e he).1, fun _ h => by cases h⟩ old
  · exact (owedStepAgrees C P Ty R m m' s st hfrom pending).2 going t other kept

/-- A scope exit is one of those steps, and starts no strand. -/
theorem otherExitStacksAgree : OtherExitStacksAgree := by
  intro C P Ty _ _ R m m' s st f callers store evs es rs n hfrom pending mode frames res going t other ne hother
  obtain ⟨_, _, found, step, _⟩ := id hfrom
  obtain ⟨_, _, next, _⟩ := ConsumeKeeps.stepBy_commit step
  have same := ExitOthers.exit_other (stepStrand_next_shape next).1 found pending mode frames res step t ne
  exact (otherStrandsAgree C P Ty R m m' s t st other hfrom going ne (same.symm.trans hother)).2

end Kernel
