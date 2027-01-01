module

public import Whitefoot.ThirdCaseExecution
public import Whitefoot.OpenOrders
public import Whitefoot.WalkSafe
public import Whitefoot.Determinism

/-! Comparison prefixes follow the root with the actual inputs, including the
host reply. They omit the turn check and exhaustion. Host termination can cut
such a prefix short but cannot be followed by another step. -/

@[expose] public section

namespace Kernel.HeapCase

open Prelude

variable {l : Linked} {env : Env} {start : EntryStart} {m n : M} {tail : List M}

def advance (l : Linked) (env : Env) (m : M) : Option M :=
  match stepStrand l.code env.noExhaustion m [] with
  | .next next effects => some (commit next effects)
  | _ => none

/-- Newest machine first, as in ExecutionFrom. -/
inductive Prefix (l : Linked) (env : Env) (start : EntryStart) : M → List M → Prop where
  | initial : Prefix l env start (startWith l.code start) []
  | more {m n : M} {tail : List M} : Prefix l env start m tail → advance l env m = some n →
      Prefix l env start n (m :: tail)

/-- A nonwaiting root needs no separate host production step. -/
structure Solo (m : M) : Prop where
  alone : ∀ s, s ≠ [] → m.strand? s = none
  running : ∀ st, m.strand? [] = some st → st.mode = .run

theorem Solo.production (h : Solo m) (env : Env) (s : StrandId) :
    produceStep env m s = none := by
  unfold produceStep
  by_cases hs : s = []
  · subst s
    cases he : m.strand? [] with
    | none => rfl
    | some st => simp [h.running st he]
  · rw [h.alone s hs]

theorem Solo.nextRoot (h : Solo m) {s : StrandId} {es : List Effect}
    (step : stepStrand l.code env m s = .next n es) : s = [] := by
  apply Classical.byContradiction
  intro hs
  cases he : m.ended <;> simp [stepStrand, he, h.alone s hs] at step

theorem Solo.next (h : Solo m) {src : StepSource} (step : stepAt l.code env m src = some n) :
    advance l env m = some n ∨ stepAt l.code env m .terminate = some n := by
  cases src with
  | terminate => exact Or.inr step
  | host s => simp [stepAt, h.production] at step
  | strand s =>
    left
    change stepBy l.code env m s = some n at step
    unfold stepBy at step
    cases hs : stepStrand l.code env m s with
    | next x es =>
      have root := h.nextRoot hs
      subst s
      rw [hs] at step
      unfold advance
      rw [stepStrand_noExhaustion _ _ _ _ (not_exhausted_of_next hs), hs]
      cases turn : stepInTurn env m [] es <;> simp [turn] at step
      exact congrArg some step
    | stop _ | absent | completed => rw [hs] at step; cases step

inductive Compared (l : Linked) (env : Env) (start : EntryStart) : M → List M → Prop where
  | ordinary {m : M} {tail : List M} : Prefix l env start m tail → Compared l env start m tail
  | terminated {m n : M} {tail : List M} : Prefix l env start m tail → stepAt l.code env m .terminate = some n →
      Compared l env start n (m :: tail)

theorem afterTermination {src : StepSource} {x : M}
    (stop : stepAt l.code env x .terminate = some m) : stepAt l.code env m src = none := by
  have ended := (terminate_shape stop).1
  cases he : m.ended with
  | none => simp [he] at ended
  | some v => cases src <;> simp [stepAt, stepBy, stepStrand, Machine.hostMay, he]

theorem Compared.more (solo : ∀ x xs, Prefix l env start x xs → Solo x)
    (prev : Compared l env start m tail) {src : StepSource}
    (step : stepAt l.code env m src = some n) : Compared l env start n (m :: tail) := by
  cases prev with
  | ordinary p =>
    rcases (solo _ _ p).next step with next | stop
    · exact .ordinary (.more p next)
    · exact .terminated p stop
  | terminated _ stop => rw [afterTermination stop] at step; cases step

theorem compareExecution (solo : ∀ x xs, Prefix l env start x xs → Solo x)
    (ex : ExecutionFrom l.code env (startWith l.code start) (m :: tail)) :
    Compared l env start m tail := by
  induction tail generalizing m with
  | nil =>
    change m = startWith l.code start at ex
    subst m
    exact .ordinary .initial
  | cons x xs ih =>
    obtain ⟨⟨src, step⟩, prev⟩ := ex
    exact (ih prev).more solo step

theorem compareReach (solo : ∀ x xs, Prefix l env start x xs → Solo x)
    (reach : Reaches l.code env (startWith l.code start) m) :
    ∃ xs, Compared l env start m xs := by
  suffices ∀ a b, Reaches l.code env a b → ∀ ys, Compared l env start a ys →
      ∃ xs, Compared l env start b xs from
    this _ _ reach [] (.ordinary .initial)
  intro a b path
  induction path with
  | refl => exact fun ys h => ⟨ys, h⟩
  | step _ _ _ _ step _ ih => exact fun _ h => ih _ (h.more solo step)

theorem Compared.normalPrefix (p : Compared l env start m tail) (normalEnd : m.endedByHost = false) :
    Prefix l env start m tail := by
  cases p with
  | ordinary h => exact h
  | terminated _ stop => exact Bool.noConfusion ((terminate_shape stop).2.1.symm.trans normalEnd)

end Kernel.HeapCase
