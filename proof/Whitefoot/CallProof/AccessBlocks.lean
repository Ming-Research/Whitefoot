import Whitefoot.CallProof.MemberTrace
import Whitefoot.ConcurrencyProof.SilentReplay
import Whitefoot.ConcurrencyProof.StrandSteps
import Whitefoot.OpenOrders

/-! # Matching visible turns up to a designated event -/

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
private theorem firstBlock (X : Cut c env last i e u v a) (acting : a ≠ .terminate)
    (start : Reaches c env (Machine.start c) m) (path : Reaches c env m u) :
    ∃ x y s, Silent c env m x ∧ x.trace = m.trace ∧ Reaches c env (Machine.start c) x ∧
      Reaches c env x u ∧ stepAt c env x s = some y ∧ s ≠ .terminate ∧
      stepEvents x y ≠ [] ∧ Reaches c env y last ∧
      ((x = u ∧ y = v ∧ s = a) ∨ (y.trace.size ≤ i ∧ Reaches c env y u)) := by
  induction path with
  | refl =>
    have he := StrandTrace.mem_events X.fresh X.seen
    exact ⟨_, _, _, .nil _, rfl, start, .refl _, X.step, acting,
      List.ne_nil_of_mem he, X.rest, .inl ⟨rfl, rfl, rfl⟩⟩
  | step x y z s step rest ih =>
    by_cases empty : stepEvents x y = []
    · obtain ⟨r, t, b, silent, trace, reach, path, next, live, vis, suffix, pos⟩ := ih X (start.tail step)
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
    ne_eq, not_true_eq_false, reduceCtorEq]

private theorem sameTrace (px : p.trace.toList <+: last.trace.toList)
    (qy : q.trace.toList <+: last.trace.toList) (length : p.trace.size = q.trace.size) :
    p.trace = q.trace := by
  rcases List.prefix_or_prefix_of_prefix px qy with h | h
  · simpa using congrArg List.toArray (h.eq_of_length (by simpa using length))
  · simpa using congrArg List.toArray (h.eq_of_length (by simpa using length.symm)).symm


/-- Only the reference cut needs to be known race-free. Its earlier
prefixes justify every exchange until the block containing i. -/
private theorem align (I : Inputs c env) (X : Cut c env last i e u v a)
    (Y : Cut c env last i e w z b) (ha : a ≠ .terminate) (hb : b ≠ .terminate) (free : ¬ Race w.trace)
    (left : Reaches c env (Machine.start c) m) (right : Reaches c env (Machine.start c) n)
    (xs : Reaches c env m u) (ys : Reaches c env n w)
    (same : m.trace = n.trace) (meet : Meet c env m n)
    (fuel : Nat) (bound : i < m.trace.size + fuel) :
    a = b ∧ u.trace = w.trace ∧ v.trace = z.trace ∧ Meet c env u w ∧
      ∀ root, e.names root → Compared c env root u w := by
  induction fuel generalizing m n with
  | zero =>
    have le := (prefix_of_reaches left xs).length_le
    simp only [Array.length_toList] at le
    exact absurd (Nat.le_trans le X.fresh) (Nat.not_le_of_lt bound)
  | succ fuel ih =>
    obtain ⟨x, x', s, sx, tx, rx, xu, step, live, vis, post, pos⟩ := firstBlock X ha left xs
    obtain ⟨y, y', t, sy, ty, ry, yw, next, active, nonempty, tail, loc⟩ := firstBlock Y hb right ys
    have equal := tx.trans (same.trans ty.symm)
    have fy : ¬ Race y.trace := fun h => free (race_of_prefix h (prefix_of_reaches ry yw))
    have fx : ¬ Race x.trace := by rwa [equal]
    have al := sx.advance I (reaches_unordered left) (reaches_unordered right) (by rwa [← tx]) meet
    have pair := sy.advance I (reaches_unordered right) (reaches_unordered rx) (by rwa [← ty]) al.symm
    obtain rfl := commonSource rx ry equal step next live active vis nonempty post tail
    obtain ⟨blocks, _, reads, more⟩ := pair.symm.visible I (reaches_unordered rx)
      (reaches_unordered ry) fx fy (openOrdersAllowEveryStep _ _ c env _ _ _ step)
      (openOrdersAllowEveryStep _ _ c env _ _ _ next) live vis nonempty
    have lengths := congrArg List.length blocks.1
    simp only [List.length_map] at lengths
    have dx := congrArg List.length (ReorderItems.trace_step rx step)
    have dy := congrArg List.length (ReorderItems.trace_step ry next)
    simp only [List.length_append, Array.length_toList] at dx dy
    have sizes : x'.trace.size = y'.trace.size := by rw [dx, dy, equal, lengths]
    have traces := sameTrace (prefix_of_reaches (rx.tail step) post)
      (prefix_of_reaches (ry.tail next) tail) sizes
    have inside := (Array.getElem?_eq_some_iff.mp X.seen).1
    have inside' := (Array.getElem?_eq_some_iff.mp Y.seen).1
    rcases pos with ⟨rfl, rfl, rfl⟩ | ⟨le, rest⟩ <;>
      rcases loc with ⟨rfl, rfl, rfl⟩ | ⟨le', rest'⟩
    · exact ⟨rfl, equal, traces, pair.symm, reads e (StrandTrace.mem_events X.fresh X.seen)⟩
    · omega
    · omega
    · refine ih (rx.tail step) (ry.tail next) rest rest' traces (more (still rest X.step)) ?_
      have positive := List.length_pos_iff.mpr vis
      rw [tx] at dx
      omega

theorem Cut.alignWith (X : Cut c env last i e u v a) (I : Inputs c env)
    (Y : Cut c env last i e w z b) (kind : e.kind = .access acc) (free : ¬ Race w.trace) :
    a = b ∧ u.trace = w.trace ∧ v.trace = z.trace ∧ Compared c env acc.place.root u w := by
  obtain ⟨_, left⟩ := event_access (StrandTrace.mem_events X.fresh X.seen) kind
  obtain ⟨_, right⟩ := event_access (StrandTrace.mem_events Y.fresh Y.seen) kind
  obtain ⟨src, before, after, _, reads⟩ := align I X Y (cause X.reach X.step left).2.1
    (cause Y.reach Y.step right).2.1 free (.refl _) (.refl _) X.reach Y.reach rfl
    ⟨_, _, .nil _, .nil _, .refl _⟩ (i + 1) (by omega)
  exact ⟨src, before, after, reads _ (StepsPass.names_access kind rfl)⟩

/-- A ready visible turn stays ready across a silent extension, so
the extension cannot step its actor or deliver a host result to it. -/
private theorem Silent.actor (path : Silent c env m n) (I : Inputs c env)
    (reach : Reached c env m) (free : ¬ Race m.trace)
    (step : stepAt c env.unordered m a = some p) (live : a ≠ .terminate)
    (visible : stepEvents m p ≠ []) {st : Strand P} (look : m.strand? a.concerns = some st) :
    n.strand? a.concerns = some st := by
  induction path generalizing p with
  | nil => exact look
  | @cons x y z s next quiet _ ih =>
    have ne : a ≠ s := by
      rintro rfl
      obtain rfl := Option.some.inj (step.symm.trans next)
      exact visible quiet
    have fork : Fork c env x p y a s := ⟨I, reach, free, step, next, live, ne, quiet⟩
    obtain ⟨w, side⟩ := fork.replay
    have vis : stepEvents y w ≠ [] := by
      intro empty
      exact visible (by simpa [empty] using side.events.symm.1)
    have other := CommutingSteps.concerned reach step next live fork.liveRight ne
    exact ih (reach.tail next) (by rwa [quiet_trace reach next quiet]) side.stepN vis
      (StrandSteps.otherKeeps reach next look other)

/-- In particular the start of a child identifies the starter's whole
record before the launch, including its stack and inherited redirects.
The two stores at that point can differ. -/
theorem Cut.sameActor {s t : StrandId} {x y : Strand P}
    (X : Cut c env last i e u v (.strand s)) (I : Inputs c env)
    (Y : Cut c env last i e w z (.strand t)) (free : ¬ Race w.trace)
    (left : u.strand? s = some x) (right : w.strand? t = some y) :
    s = t ∧ u.trace = w.trace ∧ v.trace = z.trace ∧ x = y := by
  obtain ⟨src, before, after, ⟨l, r, one, two, same⟩, _⟩ := align I X Y
    (by simp) (by simp) free (.refl _) (.refl _) X.reach Y.reach rfl
    ⟨_, _, .nil _, .nil _, .refl _⟩ (i + 1) (by omega)
  have st := StepSource.strand.inj src
  subst t
  have a₁ : l.strand? s = some x := one.actor (a := .strand s) I (reaches_unordered X.reach) (by rwa [before])
    (openOrdersAllowEveryStep _ _ c env _ _ _ X.step) (by simp)
    (List.ne_nil_of_mem (StrandTrace.mem_events X.fresh X.seen)) left
  have a₂ : r.strand? s = some y := two.actor (a := .strand s) I (reaches_unordered Y.reach) free
    (openOrdersAllowEveryStep _ _ c env _ _ _ Y.step) (by simp)
    (List.ne_nil_of_mem (StrandTrace.mem_events Y.fresh Y.seen)) right
  exact ⟨rfl, before, after, Option.some.inj (a₁.symm.trans ((same.strands s).trans a₂))⟩

#print axioms Cut.sameActor

end Kernel.AccessComparison
