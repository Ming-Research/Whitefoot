import Whitefoot.SafetyProof.SelectedPrefix
import Whitefoot.OwnProofs.Arrivals
import Whitefoot.OwnProofs.WholeRuns
import Whitefoot.DescribeProof.Prefix

/-! # The ownership evidence of a Reader execution

A suffix of the newest-first list identifies an earlier turn, including
its own prior list. The last turn has arrived but need not have run a row.
-/

namespace Kernel

open PrefixInduction ReadyArrivalsProof DescribeProof

namespace SelectedPrefix

variable {P : Type} {ms : Nat → Machine P} {m : Machine P} {xs : List (Machine P)} {n : Nat}

theorem strictSuffix (sub : (m :: xs) <:+ prior ms n) :
    ∃ i < n, m = ms i ∧ xs = prior ms i := by
  induction n with
  | zero => have := sub.length_le; simp [prior] at this
  | succ n ih =>
    rw [prior] at sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨a,b⟩ := List.cons.inj eq
      exact ⟨n, Nat.lt_succ_self _, a, b⟩
    · obtain ⟨i,lt,a,b⟩ := ih shorter
      exact ⟨i, Nat.lt_succ_of_lt lt, a, b⟩

theorem suffix (sub : (m :: xs) <:+ ms n :: prior ms n) :
    ∃ i ≤ n, m = ms i ∧ xs = prior ms i := by
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · exact ⟨n, Nat.le_refl _, List.cons.inj eq⟩
  · obtain ⟨i,lt,a,b⟩ := strictSuffix shorter
    exact ⟨i, Nat.le_of_lt lt, a, b⟩

end SelectedPrefix

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
  {n i : Nat} {m : Machine SourcePt} {xs : List (Machine SourcePt)}

/-- The two readings share one assignment. This does not change the
reader, any layout or the targets supplied by the witness. -/
def Witness.withValues (w : Witness R) (v : Machine SourcePt → Frame SourcePt → Valuation) : Witness R :=
  { w with ownVal := v, callVal := v }

theorem Witness.chooseOn (w : Witness R) (path : SelectedPrefix (R.started src start received) env ms ss n)
    (values : Nat → Frame SourcePt → Valuation) :
    ∃ v, ∀ i ≤ n, ((w.withValues v).realized src env start received).val (ms i) = values i ∧
      ((w.withValues v).realization src).val (ms i) = values i := by
  obtain ⟨v, atTurn⟩ := ArrivalValues.oneRun path.run values
  exact ⟨v, fun i le => ⟨atTurn i le, atTurn i le⟩⟩

/-- An edge of the chosen prefix, including its actual source. -/
def SelectedPrefix.Edge {P : Type} (ms : Nat → Machine P) (ss : Nat → StepSource) (n : Nat)
    (u : Machine P) (src : StepSource) (v : Machine P) : Prop :=
  ∃ j < n, u = ms j ∧ src = ss j ∧ v = ms (j + 1)

end Kernel
