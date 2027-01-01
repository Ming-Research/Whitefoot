import Whitefoot.Walk
import Whitefoot.CallProof.MixedArguments

/-! # A finite execution the kernel reads

`run` takes the steps a schedule names. `along` tests each of them, and `leads`
tests every machine on the way to one with a given trace: a machine whose trace
is no prefix of it leads there by no execution, so the walk leaves it out. -/

namespace FiniteRun

open Kernel

variable {C P : Type} [Code C P] {c : C} {env : Env} {who : Nat → StrandId}

/-- The machines of the execution in which strand `who k` takes step `k`. -/
def run (c : C) (env : Env) (who : Nat → StrandId) : Nat → Machine P
  | 0 => Machine.start c
  | k + 1 =>
    let m := run c env who k
    (stepBy c env m (who k)).getD m

/-- Whether the next `n` steps from machine `m`, the one before step `k`, are
taken and each passes `f`. -/
def along (c : C) (env : Env) (who : Nat → StrandId) (f : Nat → Machine P → Machine P → Bool) :
    Nat → Nat → Machine P → Bool
  | 0, _, _ => true
  | n + 1, k, m =>
    match stepBy c env m (who k) with
    | none => false
    | some m' => f k m m' && along c env who f n (k + 1) m'

theorem along_spec {f : Nat → Machine P → Machine P → Bool} :
    ∀ {n k : Nat}, along c env who f n k (run c env who k) = true → ∀ i, k ≤ i → i < k + n →
      stepBy c env (run c env who i) (who i) = some (run c env who (i + 1)) ∧
        f i (run c env who i) (run c env who (i + 1)) = true
  | 0, _, _, _, le, lt => absurd lt (by omega)
  | n + 1, k, h, i, le, lt => by
    unfold along at h
    cases step : stepBy c env (run c env who k) (who k) with
    | none =>
      rw [step] at h
      cases h
    | some m' =>
      rw [step] at h
      have next : run c env who (k + 1) = m' := by
        show (stepBy c env (run c env who k) (who k)).getD (run c env who k) = m'
        rw [step]
        rfl
      obtain ⟨here, rest⟩ := Bool.and_eq_true_iff.mp h
      rw [← next] at here rest step
      rcases Nat.eq_or_lt_of_le le with rfl | more
      · exact ⟨step, here⟩
      · exact along_spec rest i more (by omega)

theorem run_to {f : Nat → Machine P → Machine P → Bool} {p : Nat}
    (h : along c env who f p 0 (Machine.start c) = true) : RunTo c env (run c env who) p :=
  ⟨rfl, fun i lt => ⟨.strand (who i), (along_spec (k := 0) h i (Nat.zero_le _) (by omega)).1⟩⟩

theorem reached {ms : Nat → Machine P} {p : Nat} (R : RunTo c env ms p) :
    ∀ {k : Nat}, k ≤ p → Reaches c env (Machine.start c) (ms k)
  | 0, _ => R.1 ▸ .refl _
  | k + 1, le => by
    obtain ⟨_, step⟩ := R.2 k le
    exact (reached R (Nat.le_of_succ_le le)).tail step

/-- One machine of an execution leads to each later one. -/
theorem onward {ms : Nat → Machine P} {p : Nat} (R : RunTo c env ms p) {k : Nat} :
    ∀ {q : Nat}, k ≤ q → q ≤ p → Reaches c env (ms k) (ms q)
  | 0, le, _ => by
    obtain rfl := Nat.le_zero.mp le
    exact .refl _
  | q + 1, le, up => by
    rcases Nat.eq_or_lt_of_le le with rfl | less
    · exact .refl _
    · obtain ⟨_, step⟩ := R.2 q up
      exact (onward R (Nat.le_of_lt_succ less) (Nat.le_of_succ_le up)).tail step

/-- Whether every machine reached from `m` that may still lead to one with the
trace `last` passes `node`, in fewer than `n` steps each. -/
def leads (c : C) (env : Env) (last : List Event) (node : Machine P → Bool) : Nat → Machine P → Bool
  | 0, _ => false
  | n + 1, m => !m.trace.toList.isPrefixOf last ||
      (node m && (nextMachines c env m).all fun m' => leads c env last node n m')

theorem leads_spec {last : Machine P} {node : Machine P → Bool} {m x : Machine P} (path : Reaches c env m x)
    (rest : Reaches c env x last) :
    ∀ n, Reaches c env (Machine.start c) m → leads c env last.trace.toList node n m = true → node x = true := by
  induction path with
  | refl m =>
    intro n start h
    cases n with
    | zero => cases h
    | succ n =>
      unfold leads at h
      rw [List.isPrefixOf_iff_prefix.mpr (prefix_of_reaches start rest)] at h
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
      exact h.1
  | step m m' x src ok path ih =>
    intro n start h
    cases n with
    | zero => cases h
    | succ n =>
      unfold leads at h
      rw [List.isPrefixOf_iff_prefix.mpr (prefix_of_reaches start (.step _ _ _ _ ok (path.trans rest)))] at h
      simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
      exact ih rest n (start.tail ok) (List.all_eq_true.mp h.2 m' (mem_nextMachines ok))

/-- Every machine that leads to one of the execution passes the test. -/
theorem node_at {last : Machine P} {node : Machine P → Bool} {n : Nat}
    (h : leads c env last.trace.toList node n (Machine.start c) = true) {x : Machine P}
    (start : Reaches c env (Machine.start c) x) (rest : Reaches c env x last) : node x = true :=
  leads_spec start rest n (.refl _) h

end FiniteRun
