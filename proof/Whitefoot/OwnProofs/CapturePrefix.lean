import Whitefoot.SafetyProof.PrefixInduction
import Whitefoot.ViewsAgree

/-! # One valuation for both views of a selected execution prefix -/

namespace Kernel.CapturePrefix

open ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env}

private theorem taken_grows {ms : Nat → Machine P} {n : Nat} (run : RunTo c env ms n) :
    ∀ j ≤ n, ∀ i < j, (ms i).taken < (ms j).taken := by
  have inc (j) (hj : j < n) : (ms j).taken < (ms (j + 1)).taken := by
    obtain ⟨src, step⟩ := run.2 j hj
    have earlier : RunTo c env ms j := ⟨run.1, fun k hk => run.2 k (Nat.lt_trans hk hj)⟩
    exact StrandSteps.taken_lt
      (execution_reaches (PrefixInduction.actual earlier) _ _ (fromStart_last _ _)) step
  intro j
  induction j with
  | zero => intro _ i hi; omega
  | succ j ih =>
    intro hj i hi
    have step := inc j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact Nat.lt_trans (ih (by omega) i h) step
    · exact step

/-- Use the indexed values on this execution, and a common extension
elsewhere. Distinct executions may give the same machine different values. -/
noncomputable def valuation (ms : Nat → Machine P) (n : Nat) (values : Nat → Frame P → Valuation)
    (outside : Machine P → Frame P → Valuation) (m : Machine P) : Frame P → Valuation := by
  classical
  exact if ∃ i, i ≤ n ∧ ms i = m then
    values (Classical.epsilon fun i => i ≤ n ∧ ms i = m)
  else outside m

theorem valuation_at {ms : Nat → Machine P} {n i : Nat} (run : RunTo c env ms n)
    (hi : i ≤ n) (values : Nat → Frame P → Valuation) (outside : Machine P → Frame P → Valuation) :
    valuation ms n values outside (ms i) = values i := by
  classical
  have ex : ∃ j, j ≤ n ∧ ms j = ms i := ⟨i, hi, rfl⟩
  have unique (j) (hj : j ≤ n) (same : ms j = ms i) : j = i := by
    rcases Nat.lt_trichotomy j i with h | h | h
    · exact False.elim ((Nat.ne_of_lt (taken_grows run i hi j h)) (congrArg Machine.taken same))
    · exact h
    · exact False.elim ((Nat.ne_of_lt (taken_grows run j hj i h)) (congrArg Machine.taken same.symm))
  have found := Classical.epsilon_spec ex
  simp only [valuation, ite_eq_left ex, unique _ found.1 found.2]

/-- Restricting to an earlier prefix preserves the whole function of the
frame at every turn retained by that prefix. -/
theorem valuation_restrict {ms : Nat → Machine P} {n k i : Nat} (run : RunTo c env ms n)
    (hk : k ≤ n) (hi : i ≤ k) (values : Nat → Frame P → Valuation)
    (outside : Machine P → Frame P → Valuation) :
    valuation ms n values outside (ms i) = valuation ms k values outside (ms i) := by
  have initial : RunTo c env ms k := ⟨run.1, fun j hj => run.2 j (Nat.lt_of_lt_of_le hj hk)⟩
  exact (valuation_at run (Nat.le_trans hi hk) values outside).trans
    (valuation_at initial hi values outside).symm

omit [Code C P] in
/-- The two node correspondences are supplied by the program reading.
Both views use the same function on this prefix and on its extension. -/
theorem views_agree {Ty : Type} (own : Realized C P Ty) (calls : Realization Ty P) (vm : ViewMap)
    (ownToCall : ∀ pt fn j, own.nodeOf pt = some (fn, j) → calls.site pt = some (vm.name fn, vm.node fn j))
    (callToOwn : ∀ pt name i, calls.site pt = some (name, i) → ∃ fn j, own.nodeOf pt = some (fn, j))
    (ms : Nat → Machine P) (n : Nat) (values : Nat → Frame P → Valuation)
    (outside : Machine P → Frame P → Valuation) :
    let own' := { own with val := valuation ms n values outside }
    let calls' := { calls with val := valuation ms n values outside }
    RunsAgree vm own'.nodeOf calls' own'.val :=
  ⟨ownToCall, callToOwn, fun _ _ => rfl⟩

end Kernel.CapturePrefix
