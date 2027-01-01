module

public import Whitefoot.ConcurrencyProof.SilentFork
public import Whitefoot.ConcurrencyProof.AlikeProof
public import Whitefoot.ConcurrencyProof.ReorderItems

/-! # Finite silent extensions of cuts between event blocks -/

@[expose] public section


namespace Kernel.AccessComparison

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n p q r t : Machine P}
  {a b : StepSource}

abbrev Reached (c : C) (env : Env) (m : Machine P) :=
  Reaches c env.unordered (Machine.start c) m

inductive Silent (c : C) (env : Env) : Machine P → Machine P → Prop where
  | nil (m : Machine P) : Silent c env m m
  | cons {m n p : Machine P} {s : StepSource} : stepAt c env.unordered m s = some n → unrecorded (stepEvents m n) = [] →
      Silent c env n p → Silent c env m p

theorem quiet_trace (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m a = some n) (quiet : unrecorded (stepEvents m n) = []) :
    unrecorded n.trace.toList = unrecorded m.trace.toList := by
  rw [ReorderItems.trace_step reach step, unrecorded_append, quiet, List.append_nil]

/-- A silent step makes no race. -/
theorem quiet_free (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m a = some n)
    (quiet : unrecorded (stepEvents m n) = []) (free : ¬ Race m.trace) : ¬ Race n.trace := fun race =>
  free (race_of_append race (ReorderItems.trace_step reach step) fun e he x kind => by
    obtain ⟨b, window⟩ := silent_kind quiet he
    cases window.symm.trans kind)

namespace Silent

theorem reached (path : Silent c env m n) (reach : Reached c env m) : Reached c env n := by
  induction path with
  | nil => exact reach
  | cons step _ _ ih => exact ih (reach.tail step)

theorem append (path : Silent c env m n) (rest : Silent c env n p) : Silent c env m p := by
  induction path with
  | nil => exact rest
  | cons step quiet _ ih => exact .cons step quiet (ih rest)

theorem copy (path : Silent c env m n) (reach : Reached c env m) (other : Reached c env p)
    (same : Machine.Alike m p) : ∃ q, Silent c env p q ∧ Machine.Alike n q := by
  induction path generalizing p with
  | nil => exact ⟨_, .nil _, same⟩
  | @cons x y z s step quiet rest ih =>
    obtain ⟨w, next, label, al⟩ := alikeRespectsSteps C P c env x p y s reach other same step
    have keys : EventsAlike (stepEvents p w) (stepEvents x y) := label.2.1
    obtain ⟨v, path, eq⟩ := ih (reach.tail step) (other.tail next) al
    exact ⟨v, .cons next (by simpa [quiet] using keys.1) path, eq⟩

/-- Move one silent step to the end of a finite extension. When both
steps use the same source, the extension already includes that step. -/
theorem push (path : Silent c env m n) (I : Inputs c env) (reach : Reached c env m)
    (free : ¬ Race m.trace) (step : stepAt c env.unordered m a = some p)
    (quiet : unrecorded (stepEvents m p) = []) :
    ∃ u v, Silent c env p u ∧ Silent c env n v ∧ Machine.Alike u v := by
  induction path generalizing a p with
  | nil => exact ⟨_, _, .nil _, .cons step quiet (.nil _), .refl _⟩
  | @cons x y z s next silent rest ih =>
    by_cases eq : a = s
    · subst a
      obtain rfl := Option.some.inj (step.symm.trans next)
      exact ⟨_, _, rest, .nil _, .refl _⟩
    have running := silent_running reach step quiet
    have live : a ≠ .terminate := by
      rintro rfl
      exact StepSquare.stops step running
    have fork : Fork c env x p y a s := ⟨I, reach, free, step, next, live, eq, silent⟩
    obtain ⟨u, v, first, second, uq, vq, al⟩ := fork.diamond running
    obtain ⟨w, d, path, tail, alike⟩ := ih (reach.tail next)
      (quiet_free reach next silent free) second (by simpa [quiet] using vq.1)
    obtain ⟨w', copied, eq'⟩ := path.copy ((reach.tail next).tail second)
      ((reach.tail step).tail first) al.symm
    exact ⟨_, _, .cons first uq copied, tail, eq'.symm.trans alike⟩

end Silent

/-- Each side keeps its own actual trace. At the ends of the extensions,
`Machine.Alike` leaves out window records and allows the roots named by
each scope end in any order. -/
def Meet (c : C) (env : Env) (m n : Machine P) : Prop :=
  ∃ u v, Silent c env m u ∧ Silent c env n v ∧ Machine.Alike u v

theorem Meet.symm (h : Meet c env m n) : Meet c env n m := by
  obtain ⟨u, v, l, r, eq⟩ := h
  exact ⟨v, u, r, l, eq.symm⟩

theorem Meet.advance (h : Meet c env m n) (I : Inputs c env)
    (reach : Reached c env m) (other : Reached c env n) (free : ¬ Race m.trace)
    (step : stepAt c env.unordered m a = some p) (quiet : unrecorded (stepEvents m p) = []) :
    Meet c env p n := by
  obtain ⟨u, v, l, r, eq⟩ := h
  obtain ⟨w, d, left, more, al⟩ := l.push I reach free step quiet
  obtain ⟨d', right, final⟩ := more.copy (l.reached reach) (r.reached other) eq
  exact ⟨w, d', left, r.append right, al.trans final⟩

end Kernel.AccessComparison
