import Whitefoot

/-!
# Trial: `StopsPartition` and `AllocationTotal` from one lemma on a step's shape

When the execution has not ended, the strand is there and has not completed,
and the trusted base reports no exhaustion, the strand's step gives a next
machine, a legal wait or a stuck stop (`stepStrand_open`). Both statements
follow from that lemma by a case split. `README.md` beside this file says what
the trial is to show.
-/

namespace Kernel

variable {C P : Type}

/-- A next machine, a legal wait or a stuck stop. -/
def StrandStep.Open : StrandStep P → Prop
  | .next _ _ => True
  | .stop (.waits _) => True
  | .stop (.stuck _) => True
  | _ => False

theorem applyControl_open (env : Env) (m : Machine P) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (ctl : Control P) (eff : List Effect) :
    (applyControl env m st f callers ctl eff).Open := by
  cases ctl <;> simp only [applyControl] <;> (repeat' split) <;> exact True.intro

theorem pendingStep_open (env : Env) (m : Machine P) (st : Strand P) (p : Pending) :
    (pendingStep env m st p).Open := by
  cases p <;> simp only [pendingStep] <;> (repeat' split) <;> exact True.intro

theorem rowStep_open [Code C P] (c : C) (env : Env) (m : Machine P) (st : Strand P) :
    (rowStep c env m st).Open := by
  unfold rowStep
  split
  · exact True.intro
  · split
    · exact True.intro
    · exact applyControl_open ..

theorem stepStrand_open [Code C P] (c : C) (env : Env) (m : Machine P) (s : StrandId)
    (st : Strand P) (hend : m.ended = none) (hs : m.strand? s = some st)
    (hc : st.completed = false) (hx : m.exhausted env = false) :
    (stepStrand c env m s).Open := by
  unfold stepStrand
  split
  · simp_all
  · split
    · simp_all
    · split
      · simp_all
      · split
        · simp_all
        · dsimp only
          (repeat' split) <;>
            first
              | exact True.intro
              | exact pendingStep_open ..
              | exact rowStep_open ..

theorem stopsPartition : StopsPartition := by
  intro C P _ c env m s st hs hc hno
  cases hend : m.ended with
  | some v => exact ⟨.ended, by simp [stepStrand, hend]⟩
  | none =>
    cases hx : m.exhausted env with
    | true => exact ⟨.exhausted, by simp [stepStrand, hend, hs, hc, hx]⟩
    | false =>
      have ho := stepStrand_open c env m s st hend hs hc hx
      cases hstep : stepStrand c env m s with
      | next m' e => exact absurd hstep (hno m' e)
      | stop x => exact ⟨x, rfl⟩
      | completed => rw [hstep] at ho; exact False.elim ho
      | absent => rw [hstep] at ho; exact False.elim ho

theorem allocationTotal : AllocationTotal := by
  intro C P _ c env m s st hend hs hc
  constructor
  · intro h
    cases hx : m.exhausted env with
    | true =>
      simp only [Machine.exhausted, List.any_eq_true] at hx
      obtain ⟨x, hxm, hxe⟩ := hx
      exact ⟨x, hxm, by simpa using hxe⟩
    | false =>
      have ho := stepStrand_open c env m s st hend hs hc hx
      rw [h] at ho
      exact False.elim ho
  · intro ⟨x, hxm, hxc, hxe⟩
    have hx : m.exhausted env = true := by
      simp only [Machine.exhausted, List.any_eq_true]
      exact ⟨x, hxm, by simp [hxc, hxe]⟩
    simp [stepStrand, hend, hs, hc, hx]

end Kernel
