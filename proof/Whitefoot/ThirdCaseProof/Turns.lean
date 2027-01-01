module

public import Whitefoot.ThirdCaseProof.Prefixes

/-! At a root step, the only ordered effects of this program are a host
turn for exit_status and a host and ending turn for the entry return. -/

@[expose] public section

namespace Kernel.HeapCase

variable {l : Linked} {env : Env} {m : M} {start : EntryStart} {tail : List M}

def Ready (l : Linked) (env : Env) (m : M) : Prop :=
  m.ended.isSome ∨
    (m.originOf [] = [] ∧ ∃ n es, stepStrand l.code env.noExhaustion m [] = .next n es ∧
      (es = [] ∨ es = [.host] ∨ es = [.host, .ending]))

theorem Ready.safe (ready : Ready l env m) (solo : Solo m) (s : StrandId) (why : String) :
    stepStrand l.code env m s ≠ .stop (.stuck why) := by
  cases he : m.ended with
  | some v => simp [stepStrand, he]
  | none =>
    by_cases hs : s = []
    · subst s
      cases hx : m.exhausted env with
      | true =>
        cases ht : m.strand? [] with
        | none => simp [stepStrand, he, ht]
        | some st => cases hc : st.completed <;> simp [stepStrand, he, ht, hc, hx]
      | false =>
        rcases ready with ended | ⟨_, n, es, step, _⟩
        · simp [he] at ended
        rw [← stepStrand_noExhaustion _ _ _ _ hx, step]
        simp
    · simp [stepStrand, he, solo.alone s hs]

theorem Ready.final (ready : Ready l env m) (final : Final l.code env m) :
    m.ended.isSome ∨ m.exhausted env ∨ orderBlocked env m l.code := by
  rcases ready with ended | ⟨origin, n, es, step, effects⟩
  · exact Or.inl ended
  cases he : m.ended with
  | some v => exact Or.inl rfl
  | none =>
    right
    cases hx : m.exhausted env with
    | true => exact Or.inl rfl
    | false =>
      right
      rw [stepStrand_noExhaustion _ _ _ _ hx] at step
      have ht : terminatesBy env m.hostDone = false := by
        cases h : terminatesBy env m.hostDone with
        | false => rfl
        | true =>
          have no := final .terminate
          simp [stepAt, Machine.hostMay, he, hx] at no
          have yes := terminateStep_isSome (env := env) (m := m) h
          rw [no] at yes
          cases yes
      have blocked : stepInTurn env m [] es = false := by
        have no := final (.strand [])
        cases h : stepInTurn env m [] es with
        | false => rfl
        | true => simp [stepAt, stepBy, step, h] at no
      unfold orderBlocked
      rw [step]
      rcases effects with rfl | rfl | rfl
      · cases blocked
      · change (namesNext (m.originOf []) env.inputs.hostOrder[m.hostDone]? &&
          !terminatesBy env m.hostDone && true) = false at blocked
        simp [origin, ht] at blocked
        change (!namesNext [] env.inputs.hostOrder[m.hostDone]? || false) = true
        simp [blocked]
      · change ((namesNext (m.originOf []) env.inputs.hostOrder[m.hostDone]? &&
          !terminatesBy env m.hostDone) &&
          (namesNext (m.originOf []) env.inputs.firstEnd[m.ends]? && true)) = false at blocked
        change (!namesNext [] env.inputs.hostOrder[m.hostDone]? ||
          !namesNext [] env.inputs.firstEnd[m.ends]?) = true
        cases hh : namesNext [] env.inputs.hostOrder[m.hostDone]? <;>
          cases hf : namesNext [] env.inputs.firstEnd[m.ends]? <;>
          simp [origin, ht, hh, hf] at blocked ⊢

theorem Compared.progress {bound : Nat}
    (prefixes : ∀ x xs, Prefix l env start x xs →
      xs.length ≤ bound ∧ Solo x ∧ Ready l env x)
    (p : Compared l env start m tail) :
    tail.length ≤ bound + 1 ∧
      (∀ s next es, stepStrand l.code env m s = .next next es → s = []) ∧
      (Final l.code env m → m.ended.isSome ∨ m.exhausted env ∨ orderBlocked env m l.code) := by
  cases p with
  | ordinary pre =>
    obtain ⟨len, solo, ready⟩ := prefixes _ _ pre
    exact ⟨Nat.le.step len, fun _ _ _ step => solo.nextRoot step, ready.final⟩
  | terminated pre stop =>
    have ended := (terminate_shape stop).1
    refine ⟨Nat.succ_le_succ (prefixes _ _ pre).1, ?_, fun _ => Or.inl ended⟩
    intro s next es step
    cases he : m.ended <;> simp [he, stepStrand] at ended step

end Kernel.HeapCase
