module

import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.FirstCaseDivisionStuck
public import Whitefoot.SyntaxProof.ReferentOperand

/-!
# The divisor read by the started context's assignment

The guarded variant and the original program have different right sides
at the same position. On the unguarded variant the schedule reaches the
assignment. Compare the store's value there with what the stop implies.
-/

@[expose] public section


namespace Kernel

/-- The started context's assignment in its atomic block, at which the
division variants divide by the shared state. -/
def divisionPoint : SourcePt := { fn := "wait_until_set", pos := [0, 0, 0] }

/-- The atomic statement's binding, whose referent is the shared state the
division reads. -/
def valueBinding : String := binderName "value" [0, 0]

theorem divisionDomainFails_eq : divisionDomainFails = domainFailureText "/" := by decide +kernel

theorem guardedDivision_site :
    referentOperandSite? firstCaseParams guardedDivisionCode.source posInfo divisionPoint =
      some ("/", valueBinding) := by decide +kernel

private theorem unguardedDivision_site :
    referentOperandSite? firstCaseParams unguardedDivisionCode.source posInfo divisionPoint =
      some ("/", valueBinding) := by decide +kernel

theorem firstCase_set_noSite :
    referentOperandSite? firstCaseParams firstCaseSource posInfo divisionPoint = none := by
  decide +kernel

theorem firstCaseParams_div (vs : List Owned) :
    firstCaseParams.operation "/" [] vs = tableOperation "/" [] vs := by
  rfl

/-- Read the value directly, checking that the started context is ready,
with no copies, at the assignment to the atomic statement's binding. -/
def readDivisor (m : Machine SourcePt) : Option Int :=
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
private theorem divisor_from_stop (src : Source)
    (site : referentOperandSite? firstCaseParams src posInfo divisionPoint = some ("/", valueBinding))
    (m : Machine SourcePt)
    (b : Int) (read : readDivisor m = some b)
    (stop : stepStrand (SourceCodeK.mk src firstCaseParams) firstCaseEnv.unordered m [0] =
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
  rw [← point] at site
  rw [divisionDomainFails_eq] at stop
  obtain ⟨t, a, d, value, _, zero⟩ := divisionStuckOnlyAtZero ⟨src, firstCaseParams⟩ valueBinding
    firstCaseEnv.unordered m [0] f st firstCaseParams_div ready hs hr site stop
  rw [held] at value
  simp only [Option.some.injEq, Held.owned.injEq, Owned.int.injEq] at value
  exact ⟨f, ready, held, value.2.2.trans (zero value.2.1.symm)⟩

private theorem divisor_on_schedule (src : Source) (pre : List StrandId)
    (site : referentOperandSite? firstCaseParams src posInfo divisionPoint = some ("/", valueBinding))
    (read : (divisionAfter ⟨src, firstCaseParams⟩ pre).bind readDivisor = some 0)
    (stuck : checkDivisionStuck ⟨src, firstCaseParams⟩ pre = true) :
    ∃ m f, divisionAfter ⟨src, firstCaseParams⟩ pre = some m ∧ Ready m [0] f ∧
      rootHeld m.store f.act (referentName valueBinding) = some (.owned (.int 64 false 0)) := by
  unfold checkDivisionStuck at stuck
  cases h : divisionAfter ⟨src, firstCaseParams⟩ pre with
  | none => rw [h] at read; contradiction
  | some m =>
    rw [h] at read
    obtain ⟨b, hb⟩ : ∃ b, readDivisor m = some b := ⟨0, read⟩
    simp only [h, Bool.and_eq_true] at stuck
    obtain ⟨_, rest⟩ := stuck
    split at rest <;> try contradiction
    obtain ⟨_, stop⟩ := Bool.and_eq_true_iff.mp rest
    obtain ⟨f, ready, held, zero⟩ := divisor_from_stop src site m b hb (stuckFor_stop stop)
    exact ⟨m, f, rfl, ready, zero ▸ held⟩

theorem unguardedDivision_divisorZero :
    ∃ m f, divisionAfter unguardedDivisionCode divisionStuckSchedule = some m ∧ Ready m [0] f ∧
      rootHeld m.store f.act (referentName valueBinding) = some (.owned (.int 64 false 0)) :=
  divisor_on_schedule unguardedDivisionCode.source divisionStuckSchedule unguardedDivision_site
    divisor_measured unguardedDivision_stuckSchedule

end Kernel
