import Whitefoot.CallProof.MemberTrace
import Whitefoot.ConcurrencyProof.SilentReplay
import Whitefoot.OpenOrders

/-! # Matching visible turns up to a designated access -/

namespace Kernel.AccessComparison

open CallProof

variable {C P : Type} [Code C P] {c : C} {env : Env}
  {m n p q u v w z last : Machine P} {a b : StepSource} {i : Nat} {e : Event} {acc : Access}

/-- A factorization through the turn that adds index i. -/
structure Cut (c : C) (env : Env) (last : Machine P) (i : Nat) (e : Event)
    (u v : Machine P) (a : StepSource) : Prop where
  reach : Reaches c env (Machine.start c) u
  step : stepAt c env u a = some v
  rest : Reaches c env v last
  fresh : u.trace.size ≤ i
  seen : v.trace[i]? = some e

theorem Silent.advance (path : Silent c env m p) (I : Inputs c env)
    (left : Reached c env m) (right : Reached c env n) (free : ¬ Race m.trace)
    (h : Meet c env m n) : Meet c env p n := by
  induction path with
  | nil => exact h
  | cons step quiet _ ih =>
    exact ih (left.tail step) (by rwa [quiet_trace left step quiet])
      (h.advance I left right free step quiet)

private theorem still (path : Reaches c env m u) (step : stepAt c env u a = some v) :
    m.ended = none := by
  cases path with
  | refl => exact StepSquare.going step
  | step _ _ _ _ first _ => exact StepSquare.going first

/-- The next visible step is the marked turn or leaves it ahead.
All paths here are finite, including the leading silent segment. -/
private theorem firstBlock (X : Cut c env last i e u v a) (kind : e.kind = .access acc)
    (start : Reaches c env (Machine.start c) m) (path : Reaches c env m u) :
    ∃ x y s, Silent c env m x ∧ x.trace = m.trace ∧ Reaches c env (Machine.start c) x ∧
      Reaches c env x u ∧ stepAt c env x s = some y ∧ s ≠ .terminate ∧
      stepEvents x y ≠ [] ∧ Reaches c env y last ∧
      ((x = u ∧ y = v ∧ s = a) ∨ (y.trace.size ≤ i ∧ Reaches c env y u)) := by
  induction path with
  | refl =>
    have he := StrandTrace.mem_events X.fresh X.seen
    obtain ⟨_, listed⟩ := event_access he kind
    exact ⟨_, _, _, .nil _, rfl, start, .refl _, X.step, (cause start X.step listed).2.1,
      List.ne_nil_of_mem he, X.rest, .inl ⟨rfl, rfl, rfl⟩⟩
  | step x y z s step rest ih =>
    by_cases empty : stepEvents x y = []
    · obtain ⟨r, t, b, silent, trace, reach, path, next, live, vis, suffix, pos⟩ := ih (start.tail step) X
      exact ⟨r, t, b, .cons (openOrdersAllowEveryStep _ _ c env _ _ _ step) empty silent,
        trace.trans (quiet_trace start step empty), reach, path, next, live, vis, suffix, pos⟩
    have live : s ≠ .terminate := by
      rintro rfl
      exact StepSquare.stops step (still rest X.step)
    have le := (prefix_of_reaches (start.tail step) rest).length_le
    simp only [Array.length_toList] at le
    exact ⟨x, y, s, .nil _, rfl, start, .step _ _ _ _ step rest, step, live, empty,
      reaches_append rest (.step _ _ _ _ X.step X.rest), .inr ⟨Nat.le_trans le X.fresh, rest⟩⟩

private theorem source (step : stepAt c env m a = some p) (mem : e ∈ stepEvents m p) :
    e.strand = a.concerns ∧ e.byHost = DeterminismSteps.ofHost a := by
  obtain ⟨es, tr, all⟩ := (DeterminismSteps.grown step).trace
  rw [StepCounts.stepEvents_append tr] at mem
  exact all e mem

private theorem commonSource (left : Reaches c env (Machine.start c) m)
    (right : Reaches c env (Machine.start c) n) (same : m.trace = n.trace)
    (x : stepAt c env m a = some p) (y : stepAt c env n b = some q)
    (la : a ≠ .terminate) (lb : b ≠ .terminate)
    (vx : stepEvents m p ≠ []) (vy : stepEvents n q ≠ [])
    (px : Reaches c env p last) (qy : Reaches c env q last) : a = b := by
  obtain ⟨xs, hx⟩ := prefix_of_reaches (left.tail x) px
  obtain ⟨ys, hy⟩ := prefix_of_reaches (right.tail y) qy
  rw [ReorderItems.trace_step left x, same, List.append_assoc] at hx
  rw [ReorderItems.trace_step right y, List.append_assoc] at hy
  have eq := List.append_cancel_left (hx.trans hy.symm)
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil vx
  obtain ⟨f, fs, hf⟩ := List.exists_cons_of_ne_nil vy
  rw [hd, hf, List.cons_append, List.cons_append] at eq
  obtain rfl := (List.cons.inj eq).1
  have A := source x (e := d) (by simp [hd])
  have B := source y (e := d) (by simp [hf])
  have ids := A.1.symm.trans B.1
  have host := A.2.symm.trans B.2
  cases a <;> cases b <;> simp_all only [StepSource.concerns, DeterminismSteps.ofHost,
    ne_eq, not_true_eq_false, reduceCtorEq, StepSource.strand.injEq, StepSource.host.injEq]

private theorem sameTrace (px : p.trace.toList <+: last.trace.toList)
    (qy : q.trace.toList <+: last.trace.toList) (length : p.trace.size = q.trace.size) :
    p.trace = q.trace := by
  rcases List.prefix_or_prefix_of_prefix px qy with h | h
  · simpa using congrArg List.toArray (h.eq_of_length (by simpa using length))
  · simpa using congrArg List.toArray (h.eq_of_length (by simpa using length.symm)).symm

end Kernel.AccessComparison
