import Whitefoot.ConcurrencyProof.LateSteps
import Whitefoot.ConcurrencyProof.StepOrders

/-!
# The ordered events of a rearranged step (#1870)

A rearranged step has a label alike the one it had. So its ordered effects are
the same events (`EventsAlike.ordered`), and a step after which the execution
goes on makes no event that ends it (`runningEvents`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace ReorderEvents

open StepCounts

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {s : StrandId} {src : StepSource}

/-! ## The end of the execution -/

theorem controlEnding {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff es : List Effect} (ok : applyControl env m st f callers ctl accs eff = .next n es)
    (no : Effect.ending ∉ eff) (h : Effect.ending ∈ es) : n.ended ≠ none := by
  cases ctl <;> simp only [applyControl] at ok <;> (repeat' split at ok) <;>
    first
      | (cases ok; done)
      | (cases ok; exact absurd h no)
      | (cases ok; exact absurd h (by simp [no]))
      | (cases ok; simp [Machine.setCounts, emit_ended])

theorem owedEnding {st : Strand P} {p : Pending} {es : List Effect} (ok : pendingStep m st p = .next n es) :
    Effect.ending ∉ es := by
  cases p <;> simp only [pendingStep] at ok <;> (repeat' split at ok) <;>
    first
      | (cases ok; done)
      | (cases ok; simp; done)
      | (cases ok; split <;> simp)

/-- A strand's step that lists the end of the execution as an effect ends
it. -/
theorem strandEnding {es : List Effect} (ok : stepStrand c env m s = .next n es) (h : Effect.ending ∈ es) :
    n.ended ≠ none := by
  obtain ⟨going, ⟨x, hs, active⟩, room⟩ := stepStrand_next_shape ok
  simp only [stepStrand, going, hs, active, room, Bool.false_eq_true, ↓reduceIte] at ok
  cases hp : x.pending with
  | cons p rest =>
    simp only [hp] at ok
    exact absurd h (owedEnding ok)
  | nil =>
    cases mode : x.mode <;> simp only [hp, mode] at ok
    case run =>
      unfold rowStep at ok
      split at ok
      · cases ok
      · split at ok
        · cases ok
        · exact controlEnding ok (by simp) h
    case atomic =>
      simp only [atomicStep] at ok
      repeat' split at ok
      all_goals first
        | (cases ok; done)
        | (cases ok; simp at h; done)
    all_goals
      repeat' split at ok
      all_goals first
        | (cases ok; done)
        | (cases ok; simp at h; done)

/-- A step after which the execution goes on makes no event that ends it. -/
theorem runningEvents (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (no : src ≠ .terminate) (live : n.ended = none) : ∀ e ∈ stepEvents m n, e.ending = false := by
  have hr := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have counted := (stepCountsFromEvents C P c env m n src reach step).2.2
  suffices same : n.ends = m.ends by
    intro e he
    cases h : e.ending with
    | false => rfl
    | true =>
      have := List.countP_pos_iff.mpr ⟨e, he, h⟩
      omega
  cases src with
  | terminate => exact absurd rfl no
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨b, es, raw⟩ := stepBy_next step
    have t := (strandTally hr raw).ends
    simp only [stepBy, raw] at step
    split at step
    · cases step
      have none : es.count .ending = 0 := List.count_eq_zero.mpr fun h => strandEnding raw h live
      show b.ends + es.count .ending = m.ends
      omega
    · cases step
  | host s =>
    simp only [stepAt] at step
    split at step
    · obtain ⟨b, rfl, t⟩ := produceTally hr step
      exact t.ends
    · cases step

/-! ## Alike lists of events -/

theorem ordered_key (x : Effect) (e : Event) : ordered x e.key = ordered x e := by
  unfold Event.key
  split
  · rename_i k
    cases x <;> simp [ordered, Event.shared, Event.host, k]
  · rfl

theorem key_of_ordered {x : Effect} {e : Event} (h : ordered x e = true) : e.key = e := by
  unfold Event.key
  split
  · rename_i k
    cases x <;> simp [ordered, Event.shared, Event.host, k] at h
  · rfl

/-- Alike lists of events hold the same ordered effects. -/
theorem _root_.Kernel.EventsAlike.ordered {l l' : List Event} (h : EventsAlike l l') (x : Effect) :
    l.filter (ordered x) = l'.filter (ordered x) := by
  have keys := h.1
  clear h
  induction l generalizing l' with
  | nil =>
    cases l' with
    | nil => rfl
    | cons _ _ => simp at keys
  | cons e l ih =>
    cases l' with
    | nil => simp at keys
    | cons e' l' =>
      simp only [List.map_cons, List.cons.injEq] at keys
      have same : StepCounts.ordered x e = StepCounts.ordered x e' := by
        rw [← ordered_key x e, keys.1, ordered_key]
      cases he : StepCounts.ordered x e with
      | false =>
        rw [List.filter_cons_of_neg (by simp [he]), List.filter_cons_of_neg (by simp [← same, he])]
        exact ih keys.2
      | true =>
        have he' : StepCounts.ordered x e' = true := same ▸ he
        have eq : e = e' := by rw [← key_of_ordered he, keys.1, key_of_ordered he']
        rw [List.filter_cons_of_pos he, List.filter_cons_of_pos he', ih keys.2, eq]

end ReorderEvents
end Kernel
