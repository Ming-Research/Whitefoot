import Whitefoot.ConcurrencyLemmas
import Whitefoot.OpenOrders

/-!
# Block F1 of part L12's proofs (#824)

Proves the part of the frame statement of reads for the class of rows
(`FrameRepeatsRows`): a row that goes on, calls, makes a tail transfer,
returns, makes a host call, takes an input or ends the execution, a strand at
a host call, and the host's production of an outcome and termination, as
`x_of (h₁ : S₁) … : X` with `X` left open in `theorems.txt`. The frame
statements of writes and records are proved whole in `FrameStep.lean`, and
what a step's events decide in `FrameReads.lean`. Takes no statement as a
premise and rests on the shared lemmas of `FrameReads.lean`
(`research/investigations/spec-redesign/LEAN-L12-PROOF.md`, section 7). Its
proof splits the step function by cases.
-/

namespace Kernel
namespace FrameRows

variable {C P : Type}

/-! ## A step's turn with every order open -/

/-- With every order open, a step's turn reads nothing of the machine but
whether the host's termination has come at each place of the order of host
effects the step takes [HOST-2]. -/
theorem turnAlike {env : Env} {m n : Machine P} {s : StrandId} {e : List Effect}
    (same : ∀ i, i < e.count .host →
      terminatesBy env.unordered (n.hostDone + i) = terminatesBy env.unordered (m.hostDone + i))
    (turn : stepInTurn env.unordered m s e = true) : stepInTurn env.unordered n s e = true := by
  unfold stepInTurn at turn ⊢
  rw [List.all_eq_true] at turn ⊢
  intro i hi
  have here := turn i hi
  cases hx : e[i]? with
  | none => rfl
  | some x =>
    simp only [hx] at here ⊢
    refine inTurn_unordered env n s _ x fun host => ?_
    subst host
    have more : (e.take i).count .host < e.count .host := by
      obtain ⟨bound, at_i⟩ := List.getElem?_eq_some_iff.mp hx
      have split : (e.take i ++ e.drop i).count .host = e.count .host := by rw [List.take_append_drop]
      rw [List.count_append, List.drop_eq_getElem_cons bound, at_i, List.count_cons_self] at split
      omega
    simp only [inTurn, Bool.and_eq_true, Bool.not_eq_true'] at here
    exact (same _ more).trans here.2

/-! ## The host's termination -/

/-- The host's termination appends its one event. -/
theorem terminationEvents {x : Machine P} (kept : x.record = true) (v : Held) (es : List Effect) :
    stepEvents x (commit { x with
      ended := some v
      endedByHost := true
      trace := if x.record then x.trace.push
        { strand := [], kind := .hostTermination v, origin := [], byHost := true } else x.trace } es) =
      [{ strand := [], kind := .hostTermination v, origin := [], byHost := true }] := by
  show List.drop x.trace.size (if x.record then x.trace.push _ else x.trace).toList = _
  rw [ite_eq_left kept, Array.toList_push, ← Array.length_toList, List.drop_left]

/-- The host's termination is taken alike where the end, the root context's
record and whether the termination has come agree: `FrameRepeatsRows` at this
source. -/
theorem terminationRepeats [Code C P] {c : C} {env : Env} {m m' n : Machine P}
    (kept : m.record = true) (step : stepAt c env.unordered m .terminate = some m')
    (ag : ReadsAgree env.unordered m n m' []) :
    ∃ n', stepAt c env.unordered n .terminate = some n' ∧ EventsAlike (stepEvents n n') (stepEvents m m') ∧
      n'.strand? [] = m'.strand? [] ∧
      n'.counts (m.originOf []) = m'.counts (m.originOf []) ∧
      n'.ended = m'.ended ∧
      (∀ q, (∃ e ∈ stepEvents m m', ∃ a, e.kind = .access a ∧ a.writes = true ∧ a.place.covers q = true) →
        n'.store.get? q = m'.store.get? q) ∧
      (∀ e ∈ stepEvents m m', ∀ o ∈ e.objects, n'.obj? o = m'.obj? o) ∧
      ∀ e ∈ stepEvents m m', ∀ t, e.kind = .start t → n'.strand? t = m'.strand? t := by
  change (if m.hostMay env.unordered = true then terminateStep env.unordered m else none) = some m' at step
  split at step
  case isFalse => cases step
  rename_i may
  have may' : n.hostMay env.unordered = true := by
    simp only [Machine.hostMay, exhausted_unordered] at may ⊢
    rw [ag.ended]
    exact may
  unfold terminateStep at step
  split at step
  case h_2 => cases step
  rename_i k status due
  split at step
  case isFalse => cases step
  rename_i reached
  cases step
  have ev := terminationEvents kept status [.host, .ending]
  have come := ag.terminates 0 (by rw [ev]; exact Nat.zero_lt_one)
  simp only [terminatesBy, due, Nat.add_zero, decide_eq_decide] at come
  have reached' := come.mpr reached
  have kept' : n.record = true := ag.record.trans kept
  have ev' := terminationEvents kept' status [.host, .ending]
  refine ⟨commit { n with
      ended := some status
      endedByHost := true
      trace := if n.record then n.trace.push
        { strand := [], kind := .hostTermination status, origin := [], byHost := true } else n.trace }
      [.host, .ending], ?_, ?_, ag.strand, ag.counts, rfl, ?_, ?_, ?_⟩
  · show (if n.hostMay env.unordered = true then terminateStep env.unordered n else none) = _
    rw [ite_eq_left may']
    simp only [terminateStep, due]
    rw [ite_eq_left reached']
  · rw [ev, ev']
    exact EventsAlike.refl _
  · rintro q ⟨e, he, a, hk, _⟩
    rw [ev] at he
    cases List.mem_singleton.mp he
    cases hk
  · intro e he o ho
    rw [ev] at he
    cases List.mem_singleton.mp he
    simp [Event.objects, EvKind.objectUse] at ho
  · intro e he t hk
    rw [ev] at he
    cases List.mem_singleton.mp he
    cases hk

end FrameRows
end Kernel
