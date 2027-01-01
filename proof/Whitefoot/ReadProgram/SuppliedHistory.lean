module

public import Whitefoot.SafetyPremises.States
public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.DescribeProof.CallerRecords

/-! # Entry and subsequent turns of a supplied activation on one history -/

@[expose] public section

namespace Kernel.SuppliedRunsFor
open PrefixInduction DescribeProof

variable {C : Type} [Code C SourcePt] {code : C} {layout : PointLayout SourcePt}
  {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {m₀ m : Machine SourcePt} {s₀ s : StrandId} {st₀ st : Strand SourcePt}
  {f₀ f : Frame SourcePt} {fn : String} {sig : EntrySig (R.setting src)}
  {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}

/-- Keep the caller's choice of execution, in particular the histories
quantified by CloseReturnsFor. The entry can be the current cut. -/
theorem onHistory (formed : start.Formed)
    (h : SuppliedRunsFor (R := R) src env start code layout m₀ s₀ st₀ f₀ m s st f fn sig ty written)
    {before later : List (Machine SourcePt)}
    (ex : Execution (⟨code, start, formed⟩ : Started C) env (m :: later))
    (same : FrameSlot.Same (m₀ :: before) (m :: later) s₀ s st₀ st f₀ f) :
    let c : Started C := ⟨code, start, formed⟩
    ∃ ms i, RunTo c env ms later.length ∧ i ≤ later.length ∧
      ms i = m₀ ∧ prior ms i = before ∧ ms later.length = m ∧ prior ms later.length = later ∧
      RunningFrame c env (ms i) s₀ st₀ f₀ ∧ RunningFrame c env (ms later.length) s st f := by
  obtain ⟨ms, run, last, tail⟩ := indexed ex
  have cut := same.through.ordered
  have within : (m₀ :: before) <:+ ms later.length :: prior ms later.length := by
    rw [last, tail]
    exact cut
  obtain ⟨i, le, first, rest⟩ := SelectedPrefix.suffix within
  refine ⟨ms, i, run, le, first.symm, rest.symm, last, tail, ?_, ?_⟩
  · rw [← first]
    exact ⟨newest_reached (execution_suffix _ _ _ ex cut), h.began.2⟩
  · rw [last]
    exact ⟨newest_reached ex, h.runs.2⟩

/-- Use the execution inside Invocation when no particular return
history has been fixed. Both strand witnesses are the original ones. -/
theorem interval (formed : start.Formed)
    (h : SuppliedRunsFor (R := R) src env start code layout m₀ s₀ st₀ f₀ m s st f fn sig ty written) :
    let c : Started C := ⟨code, start, formed⟩
    ∃ ms i n, RunTo c env ms n ∧ i ≤ n ∧ ms i = m₀ ∧ ms n = m ∧
      RunningFrame c env (ms i) s₀ st₀ f₀ ∧ RunningFrame c env (ms n) s st f ∧
      FrameSlot.Same (ms i :: prior ms i) (ms n :: prior ms n) s₀ s st₀ st f₀ f := by
  obtain ⟨before, later, ex, same⟩ := h.invocation
  have actualRun := (executionFrom_started (c := (⟨code, start, formed⟩ : Started C)) _).mp ex
  obtain ⟨ms, i, run, le, first, rest, last, tail, began, now⟩ := h.onHistory formed actualRun same
  refine ⟨ms, i, later.length, run, le, first, last, began, now, ?_⟩
  rw [first, rest, last, tail]
  exact same

/-- Record a source for every intervening step. The last machine need
not have a successor, so this also applies before a final execRow. -/
def OtherSteps (code : C) (env : Env) (ms : Nat → Machine SourcePt) (s : StrandId) (i n : Nat) : Prop :=
  ∀ k, i ≤ k → k < n → ∃ by_, by_ ≠ StepSource.strand s ∧
    stepAt code env (ms k) by_ = some (ms (k + 1))

theorem firstTurn {ms : Nat → Machine SourcePt} {i n : Nat}
    (run : RunTo code env ms n) (s : StrandId) (le : i ≤ n) :
    OtherSteps code env ms s i n ∨
      ∃ j, i ≤ j ∧ j < n ∧ OtherSteps code env ms s i j ∧
        stepBy code env (ms j) s = some (ms (j + 1)) := by
  induction n with
  | zero => exact .inl fun _ _ lt => by omega
  | succ n ih =>
    by_cases past : i ≤ n
    · rcases ih ⟨run.1, fun k lt => run.2 k (by omega)⟩ past with earlier | ⟨j, lo, hi, prev, step⟩
      · obtain ⟨by_, step⟩ := run.2 n (by omega)
        by_cases own : by_ = .strand s
        · subst by_
          exact .inr ⟨n, past, Nat.lt_succ_self _, earlier, step⟩
        · left
          intro k lo hi
          by_cases last : k = n
          · subst k
            exact ⟨by_, own, step⟩
          exact earlier k lo (by omega)
      · exact .inr ⟨j, lo, by omega, prev, step⟩
    · exact .inl fun _ lo hi => by omega

#print axioms interval
#print axioms firstTurn

end Kernel.SuppliedRunsFor
