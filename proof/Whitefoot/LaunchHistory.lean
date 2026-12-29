import Whitefoot.ReferenceLedger
import Whitefoot.SafetyProof.PrefixInduction

/-! # The ledger along one execution [REF-1]

Keep the source of every step. A cut uses the very same assignment on
machines, even if some other execution ends at the same machine. -/

namespace Kernel.ArrivalValues

open ReadyArrivalsProof

/-- The ordinal of a turn on a given execution can be recovered from
its machine. This makes no uniqueness claim about histories. -/
theorem oneRun {C P A : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {n : Nat}
    (run : RunTo c env ms n) (v : Nat → A) :
    ∃ val : Machine P → A, ∀ i ≤ n, val (ms i) = v i := by
  classical
  have inc : ∀ i < n, (ms i).taken < (ms (i + 1)).taken := by
    intro i hi
    obtain ⟨s, step⟩ := run.2 i hi
    have earlier : RunTo c env ms i := ⟨run.1, fun j hj => run.2 j (Nat.lt_trans hj hi)⟩
    exact StrandSteps.taken_lt (execution_reaches (PrefixInduction.actual earlier) _ _ (fromStart_last _ _)) step
  have grows : ∀ j ≤ n, ∀ i < j, (ms i).taken < (ms j).taken := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have lt := inc j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact Nat.lt_trans (ih (by omega) i h) lt
      · exact lt
  refine ⟨fun m => v (Classical.epsilon fun j => j ≤ n ∧ ms j = m), ?_⟩
  intro i hi
  have unique : ∀ j, j ≤ n ∧ ms j = ms i → j = i := by
    rintro j ⟨hj, eq⟩
    rcases Nat.lt_trichotomy j i with h | h | h
    · exact False.elim ((Nat.ne_of_lt (grows i hi j h)) (congrArg Machine.taken eq))
    · exact h
    · exact False.elim ((Nat.ne_of_lt (grows j hj i h)) (congrArg Machine.taken eq.symm))
  have ex : ∃ j, j ≤ n ∧ ms j = ms i := ⟨i, hi, rfl⟩
  exact congrArg v (unique _ (Classical.epsilon_spec ex))

end Kernel.ArrivalValues

namespace Kernel.Ledger

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {src : Nat → StepSource} {n : Nat}

/-- The record before turn i, using only the first i transitions. -/
def along (c : Started SiteCode) (ms : Nat → Machine SourcePt) (src : Nat → StepSource) : Nat → Ledger
  | 0 => {}
  | i + 1 => (along c ms src i).step c.code.base.params c.code.base.source (ms i) (src i) (ms (i + 1))

/-- An assignment only constrains machines visited through the chosen turn. -/
structure OnPrefix (c : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt) (src : Nat → StepSource)
    (n : Nat) (history : Machine SourcePt → Ledger) : Prop where
  start : ms 0 = Machine.start c
  taken : ∀ i < n, stepAt c env (ms i) (src i) = some (ms (i + 1))
  recorded : ∀ i ≤ n, history (ms i) = along c ms src i

theorem onPrefix (start : ms 0 = Machine.start c)
    (taken : ∀ i < n, stepAt c env (ms i) (src i) = some (ms (i + 1))) :
    ∃ history, OnPrefix c env ms src n history := by
  have run : RunTo c env ms n := ⟨start, fun i lt => ⟨src i, taken i lt⟩⟩
  obtain ⟨h, eq⟩ := ArrivalValues.oneRun run (along c ms src)
  exact ⟨h, start, taken, eq⟩

variable {history : Machine SourcePt → Ledger}

theorem OnPrefix.cut (h : OnPrefix c env ms src n history) {q : Nat} (le : q ≤ n) :
    OnPrefix c env ms src q history :=
  ⟨h.start, fun i lt => h.taken i (Nat.lt_of_lt_of_le lt le), fun i hi => h.recorded i (Nat.le_trans hi le)⟩

theorem OnPrefix.followed (h : OnPrefix c env ms src n history) :
    Followed c env (ms n) (history (ms n)) := by
  induction n with
  | zero => rw [h.recorded 0 (Nat.le_refl _), h.start, along]; exact .start
  | succ i ih =>
    have prev := ih (h.cut (Nat.le_succ i))
    rw [h.recorded i (Nat.le_succ i)] at prev
    rw [h.recorded _ (Nat.le_refl _), along]
    exact .step prev (h.taken i (Nat.lt_succ_self _))

theorem OnPrefix.extend (h : OnPrefix c env ms src n history)
    (next : stepAt c env (ms n) (src n) = some (ms (n + 1))) :
    ∃ later, OnPrefix c env ms src (n + 1) later ∧ ∀ i ≤ n, later (ms i) = history (ms i) := by
  have steps : ∀ i < n + 1, stepAt c env (ms i) (src i) = some (ms (i + 1)) := by
    intro i lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | rfl
    · exact h.taken i before
    · exact next
  obtain ⟨later, ext⟩ := onPrefix h.start steps
  exact ⟨later, ext, fun i hi => ((ext.cut (Nat.le_succ n)).recorded i hi).trans (h.recorded i hi).symm⟩

end Kernel.Ledger
