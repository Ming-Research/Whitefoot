module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseDivision
public import Whitefoot.FirstCaseSchedules

/-!
# The division variants on one schedule

`UnguardedDivisionStuck` and `GuardedDivisionWaitsAtZero`
(`FirstCaseDivision.lean`) each name a machine one schedule reaches. As in
`FirstCaseSchedules.lean`, each schedule is written as the strands that
step, in order, from the start; a check computes the machine they reach,
with every order open, and tests the statement's situation there; the
kernel evaluates the check (`decide +kernel`), and a lemma turns a passing
check into the statement.

On the unguarded variant, the root context's five steps start the context
of `wait_until_set`, whose two steps begin its atomic statement and, with
no guard to wait for, take effect while the state is still 0: its next
step, the block's division, is stuck. On the guarded variant, the started
context's step that begins the statement leaves it waiting at its guard,
the state being 0. As a control, on the guarded variant the schedule to
that machine runs and the started context's next step there is not stuck.
-/

@[expose] public section


namespace Kernel

/-- The machine the steps of the strands `pre` reach from the start of `c`,
with every order open, if every step is allowed. -/
def divisionAfter (c : SourceCodeK) (pre : List StrandId) : Option (Machine SourcePt) :=
  stepsAlong c firstCaseEnv.unordered pre (Machine.start c)

/-- The object strand `s`'s atomic statement holds, if it holds one. -/
def heldBy (m : Machine SourcePt) (s : StrandId) : Option ObjId :=
  match m.strand? s with
  | some st => st.holding.head?
  | none => none

/-- Whether strand `s`'s next step in `c`, with every order open, is stuck
for the reason `why`. -/
def stuckFor (c : SourceCodeK) (m : Machine SourcePt) (s : StrandId) (why : String) : Bool :=
  match stepStrand c firstCaseEnv.unordered m s with
  | .stop x => decide (x = .stuck why)
  | _ => false

/-- Whether strand `s`'s next step in `c`, with every order open, waits at
the atomic statement on `o`. -/
def waitsIn (c : SourceCodeK) (m : Machine SourcePt) (s : StrandId) (o : ObjId) : Bool :=
  match stepStrand c firstCaseEnv.unordered m s with
  | .stop x => decide (x = .waits (.atomic o))
  | _ => false

/-- `UnguardedDivisionStuck`'s situation at the machine the steps `pre`
reach in `c`, as a check. -/
def checkDivisionStuck (c : SourceCodeK) (pre : List StrandId) : Bool :=
  match divisionAfter c pre with
  | some m =>
    !(m.trace.toList.any (isAtomicEffectOf [])) &&
      match heldBy m [0] with
      | some o => stateIs m o 0 && stuckFor c m [0] divisionDomainFails
      | none => false
  | none => false

/-- `GuardedDivisionWaitsAtZero`'s situation at the machine the steps `pre`
reach in `c`, as a check. -/
def checkDivisionWaits (c : SourceCodeK) (pre : List StrandId) : Bool :=
  match divisionAfter c pre with
  | some m =>
    !(m.trace.toList.any (isAtomicEffectOf [])) &&
      match atAtomic m [0] with
      | some o => stateIs m o 0 && waitsIn c m [0] o
      | none => false
  | none => false

private theorem eq_false_of_not' {b : Bool} (h : (!b) = true) : b = false := by
  cases b <;> simp_all

theorem heldBy_some {m : Machine SourcePt} {s : StrandId} {o : ObjId} (h : heldBy m s = some o) :
    ∃ st, m.strand? s = some st ∧ o ∈ st.holding := by
  unfold heldBy at h
  split at h
  · rename_i st hst
    refine ⟨st, hst, ?_⟩
    cases hh : st.holding with
    | nil => simp [hh] at h
    | cons x xs =>
      have e : x = o := by simpa [hh] using h
      subst e
      simp
  · simp at h

theorem stuckFor_stop {c : SourceCodeK} {m : Machine SourcePt} {s : StrandId} {why : String}
    (h : stuckFor c m s why = true) : stepStrand c firstCaseEnv.unordered m s = .stop (.stuck why) := by
  unfold stuckFor at h
  split at h
  · rename_i x hx
    rw [hx, of_decide_eq_true h]
  · simp at h

theorem waitsIn_stop {c : SourceCodeK} {m : Machine SourcePt} {s : StrandId} {o : ObjId}
    (h : waitsIn c m s o = true) : stepStrand c firstCaseEnv.unordered m s = .stop (.waits (.atomic o)) := by
  unfold waitsIn at h
  split at h
  · rename_i x hx
    rw [hx, of_decide_eq_true h]
  · simp at h

theorem divisionAfter_reaches {c : SourceCodeK} {pre : List StrandId} {m : Machine SourcePt}
    (h : divisionAfter c pre = some m) : Reaches c firstCaseEnv.unordered (Machine.start c) m :=
  stepsAlong_reaches pre _ _ h

theorem checkDivisionStuck_holds {pre : List StrandId}
    (h : checkDivisionStuck unguardedDivisionCode pre = true) : UnguardedDivisionStuck := by
  unfold checkDivisionStuck at h
  split at h
  · rename_i m hm
    simp only [Bool.and_eq_true] at h
    obtain ⟨noEffect, rest⟩ := h
    cases ho : heldBy m [0] with
    | none => simp [ho] at rest
    | some o =>
      simp only [ho, Bool.and_eq_true] at rest
      obtain ⟨st, hst, hmem⟩ := heldBy_some ho
      exact ⟨m, o, st, divisionAfter_reaches hm, hst, hmem, stateIs_holds rest.1,
        eq_false_of_not' noEffect, stuckFor_stop rest.2⟩
  · simp at h

theorem checkDivisionWaits_holds {pre : List StrandId}
    (h : checkDivisionWaits guardedDivisionCode pre = true) : GuardedDivisionWaitsAtZero := by
  unfold checkDivisionWaits at h
  split at h
  · rename_i m hm
    simp only [Bool.and_eq_true] at h
    obtain ⟨noEffect, rest⟩ := h
    cases ho : atAtomic m [0] with
    | none => simp [ho] at rest
    | some o =>
      simp only [ho, Bool.and_eq_true] at rest
      exact ⟨m, o, divisionAfter_reaches hm, atAtomic_some ho, stateIs_holds rest.1,
        eq_false_of_not' noEffect, waitsIn_stop rest.2⟩
  · simp at h

/-! ## The schedules -/

/-- The root context's five steps, to its start of the context of
`wait_until_set`, then that context's two steps: it begins its atomic
statement and takes effect. -/
def divisionStuckSchedule : List StrandId := List.replicate 5 [] ++ List.replicate 2 [0]

/-- The root context's five steps, then the started context's step that
begins its atomic statement. -/
def divisionWaitsSchedule : List StrandId := List.replicate 5 [] ++ [[0]]

theorem unguardedDivision_stuckSchedule :
    checkDivisionStuck unguardedDivisionCode divisionStuckSchedule = true := by
  decide +kernel

theorem guardedDivision_waitsSchedule :
    checkDivisionWaits guardedDivisionCode divisionWaitsSchedule = true := by
  decide +kernel

/-- Control: on the guarded variant the schedule that begins the started
context's atomic statement runs, and that context's next step there is not
stuck at the division: it waits at the guard instead
(`guardedDivision_waitsSchedule`). -/
theorem guardedDivision_waitsSchedule_not_stuck :
    ((divisionAfter guardedDivisionCode divisionWaitsSchedule).map fun m =>
      stuckFor guardedDivisionCode m [0] divisionDomainFails) = some false := by
  decide +kernel

theorem unguardedDivisionStuck : UnguardedDivisionStuck :=
  checkDivisionStuck_holds unguardedDivision_stuckSchedule

theorem guardedDivisionWaitsAtZero : GuardedDivisionWaitsAtZero :=
  checkDivisionWaits_holds guardedDivision_waitsSchedule

/-- The unguarded variant is not safe in the sense of SAFE-1 [EXEC-7]: an
execution reaches a stuck strand. -/
theorem unguardedDivision_not_safe : ¬ SafeRuns unguardedDivisionCode firstCaseEnv := by
  intro safe
  obtain ⟨m, _, _, reach, _, _, _, _, stuck⟩ := unguardedDivisionStuck
  exact (safe m reach).1 [0] divisionDomainFails stuck

end Kernel
