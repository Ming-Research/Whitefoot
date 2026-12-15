import Whitefoot.FirstCaseDivisionStuck
import Whitefoot.ReferentOperand

/-!
# The divisor read by the started context's assignment

The guarded variant and the original program have different right sides
at the same position. On the unguarded variant the schedule reaches the
assignment. Compare the store's value there with what the stop implies.
-/

namespace Kernel

private def divisionPoint : SourcePt := { fn := "wait_until_set", pos := [0, 0, 0] }

private def valueBinding : String := binderName "value" [0, 0]

theorem divisionDomainFails_eq : divisionDomainFails = domainFailureText "/" := by decide +kernel

theorem guardedDivision_site :
    referentOperandSite? firstCaseParams guardedDivisionCode.source posInfo divisionPoint =
      some ("/", valueBinding) := by decide +kernel

theorem firstCase_set_noSite :
    referentOperandSite? firstCaseParams firstCaseSource posInfo divisionPoint = none := by
  decide +kernel

theorem firstCaseParams_div (vs : List Owned) :
    firstCaseParams.operation "/" [] vs = tableOperation .canonical "/" [] vs := by
  rfl

/-- Read the value directly, checking that the started context is ready,
with no copies, at the assignment to the atomic statement's binding. -/
private def readDivisor (m : Machine SourcePt) : Option Int :=
  match m.ended, m.strand? [0] with
  | none, some st =>
    match st.completed, st.pending, st.mode, st.frames, st.redirect with
    | false, [], .run, f :: _, [] =>
      if f.point = divisionPoint then
        match rootHeld m.store f.act (referentName valueBinding) with
        | some (.owned (.int 64 false b)) => some b
        | _ => none
      else none
    | _, _, _, _, _ => none
  | _, _ => none

private theorem divisor_measured :
    (divisionAfter unguardedDivisionCode divisionStuckSchedule).bind readDivisor = some 0 := by
  decide +kernel

/-- Deduce the divisor from the stop with only its type known. -/
private theorem divisor_from_stop (bridge : DivisionStuckOnlyAtZero) (m : Machine SourcePt)
    (b : Int) (read : readDivisor m = some b)
    (stop : stepStrand unguardedDivisionCode firstCaseEnv.unordered m [0] =
      .stop (.stuck divisionDomainFails)) :
    ∃ f, Ready m [0] f ∧ rootHeld m.store f.act (referentName valueBinding) =
        some (.owned (.int 64 false b)) ∧ b = 0 := by
  unfold readDivisor at read
  split at read <;> try contradiction
  rename_i st he hs
  split at read <;> try contradiction
  rename_i f rest hc hp hm hf hr
  split at read <;> try contradiction
  rename_i point
  split at read <;> try contradiction
  rename_i x held
  cases Option.some.inj read
  have ready : Ready m [0] f := ⟨he, st, hs, hc, hp, hm, rest, hf⟩
  have site : referentOperandSite? firstCaseParams unguardedDivisionCode.source posInfo f.point =
      some ("/", valueBinding) := by rw [point]; decide +kernel
  rw [divisionDomainFails_eq] at stop
  obtain ⟨t, a, d, value, _, zero⟩ := bridge unguardedDivisionCode .canonical valueBinding
    firstCaseEnv.unordered m [0] f st firstCaseParams_div ready hs hr site stop
  rw [held] at value
  simp only [Option.some.injEq, Held.owned.injEq, Owned.int.injEq] at value
  exact ⟨f, ready, held, value.2.2.trans (zero value.2.1.symm)⟩

theorem unguardedDivision_divisorZero (bridge : DivisionStuckOnlyAtZero) :
    ∃ m f, divisionAfter unguardedDivisionCode divisionStuckSchedule = some m ∧ Ready m [0] f ∧
      rootHeld m.store f.act (referentName valueBinding) = some (.owned (.int 64 false 0)) := by
  have read := divisor_measured
  have stuck := unguardedDivision_stuckSchedule
  unfold checkDivisionStuck at stuck
  cases h : divisionAfter unguardedDivisionCode divisionStuckSchedule with
  | none => simp [h] at read
  | some m =>
    rw [h] at read
    obtain ⟨b, hb⟩ : ∃ b, readDivisor m = some b := ⟨0, read⟩
    simp only [h, Bool.and_eq_true] at stuck
    obtain ⟨_, rest⟩ := stuck
    split at rest <;> try contradiction
    obtain ⟨_, stop⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨f, ready, held, zero⟩ := divisor_from_stop bridge m b hb (stuckFor_stop stop)
    exact ⟨m, f, rfl, ready, zero ▸ held⟩

end Kernel
