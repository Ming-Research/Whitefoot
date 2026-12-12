import Whitefoot.ConcurrencyProof.MemberDefined

/-! # From positions at a finite prefix to defined member steps

A parent needs each child's return from the launch it witnessed. The
family supplied by the induction (#1132) keeps that launch for each
member. Here we recover the current comparison and use it at the endpoint.
-/

namespace Kernel

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m n start : Machine P}
  {y : StrandId} {k : MemberKey} {st : Strand P} {b : MemberSite P} {ids : List StrandId}

/-- Weaken only the postcondition, retaining the step and its effects. -/
private theorem weaken {post post' : Machine P → Prop} (step : MemberStepResult c env m y post)
    (project : ∀ next, post next → post' next) : MemberStepResult c env m y post' := by
  obtain ⟨next, effects, raw, keep⟩ := step
  exact ⟨next, effects, raw, fun turn => project _ (keep turn)⟩

/-- Forget the chosen launch when only a comparison is needed. -/
theorem MemberStepResult.comparison
    (step : MemberStepResult c env m y (MemberAdvance c env m y k st start n)) :
    MemberStepResult c env m y (fun next => ∃ t, MemberComparison c env next y k t) := by
  apply weaken step
  rintro next ⟨t, (⟨u, pos⟩ | ⟨site, children, wait, _⟩)⟩
  · exact ⟨t, .inl ⟨start, u, pos⟩⟩
  · exact ⟨t, .inr ⟨site, children, n, wait⟩⟩

/-- The paused position already supplies a launch for the existential
form of the join result. -/
theorem MemberStepResult.resumed
    (step : MemberStepResult c env m y (MemberResume c env y k b n))
    (wait : MemberWaiting c env m y k st b ids n) :
    MemberStepResult c env m y (fun next =>
      ∃ t start u, MemberPosition c env next y k t start u ∧ t.completed = false ∧
        (∃ after, stepBy c env.solo n y = some after ∧
          StepsAlone c env.solo y (fun _ => True) after u) ∧
        ∃ f fs, t.frames = f :: fs ∧ f.point = b.next) := by
  apply weaken step
  intro next resume
  obtain ⟨launch, pos⟩ := wait.paused
  obtain ⟨t, u, result⟩ := resume launch pos
  exact ⟨t, launch, u, result⟩

variable {birth : StrandId → MemberKey → Machine P}

/-- A returned child cannot be a suspended starter. -/
theorem MemberPrefixFamily.completed (family : MemberPrefixFamily c env m birth)
    (member : (y, k) ∈ m.members) (taken : k.taken = true)
    (current : m.strand? y = some st) (done : st.completed = true) :
    ∃ u, MemberPosition c env m y k st (birth y k) u := by
  obtain ⟨t, lookup, state⟩ := family y k member taken
  have same := Option.some.inj (lookup.symm.trans current)
  subst t
  rcases state with ⟨u, pos⟩ | ⟨site, children, solo, paused⟩
  · exact ⟨u, pos⟩
  · exact absurd (paused.incomplete.symm.trans done) Bool.false_ne_true

/-- Extend the occurrence to the current machine and obtain each child
from its current lookup. Only a completed child owes a solo return. -/
theorem MemberSuspension.waiting (pause : MemberSuspension c env m birth y k st b ids n)
    (family : MemberPrefixFamily c env m birth) (current : m.strand? y = some st) :
    MemberWaiting c env m y k st b ids n := by
  have saved := pause.saved
  refine ⟨?_, ⟨birth y k, pause.paused⟩, current, saved.waiting, saved.pending, saved.same, ?_⟩
  · obtain ⟨before, lookup, mode, pending, frames, row, taken, step, _⟩ := saved.launch
    exact ⟨before, lookup, mode, pending, frames, row, taken, step, pause.path⟩
  · intro z childId
    obtain ⟨_, key, _, atLaunch, fresh, _⟩ := saved.children z childId
    obtain ⟨member, taken, assigned⟩ := pause.added z key atLaunch fresh
    obtain ⟨child, lookup, _⟩ := family z key member taken
    refine ⟨child, key, lookup, atLaunch, fresh, ?_⟩
    intro done
    rw [← assigned]
    exact family.completed member taken lookup done

theorem MemberPrefixFamily.comparison (family : MemberPrefixFamily c env m birth)
    (member : (y, k) ∈ m.members) (taken : k.taken = true) (current : m.strand? y = some st) :
    MemberComparison c env m y k st := by
  obtain ⟨t, lookup, state⟩ := family y k member taken
  have same := Option.some.inj (lookup.symm.trans current)
  subst t
  rcases state with ⟨u, pos⟩ | ⟨site, children, solo, paused⟩
  · exact .inl ⟨birth y k, u, pos⟩
  · exact .inr ⟨site, children, solo, paused.waiting family current⟩

end

theorem memberPrefixesMatch_of_positions (positions : MemberPrefixPositions) :
    MemberPrefixesMatch := by
  intro C P Q _ c env J V den T m facts y k st member taken live current _
  obtain ⟨_, family⟩ := positions C P Q c env J V den T m facts live
  exact family.comparison member taken current

theorem takenMemberStepsDefined_of_induction
    (places : MemberPlacesStable) (ordinary : MemberStepTransfers) (join : MemberJoinTransfers)
    (restrict : MemberFactsRestrict) (births : MemberBirths) (other : MemberOtherSteps)
    (induct : MemberFactsRestrict → MemberBirths → MemberOtherSteps →
      MemberPlacesStable → MemberStepTransfers → MemberJoinTransfers → MemberPrefixPositions) :
    TakenMemberStepsDefined :=
  takenMemberStepsDefined_of places ordinary join
    (memberPrefixesMatch_of_positions (induct restrict births other places ordinary join))

end Kernel
