module

public import Whitefoot.CallProof.MemberTrace
public import Whitefoot.ConcurrencyProof.SilentReplay
public import Whitefoot.OpenOrders

/-! # Matching visible turns up to a designated access -/

@[expose] public section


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
    exact ih (left.tail step) (quiet_free left step quiet free)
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
    ∃ x y s, Silent c env m x ∧ (unrecorded x.trace.toList = unrecorded m.trace.toList ∧
        m.trace.toList <+: x.trace.toList) ∧ Reaches c env (Machine.start c) x ∧
      Reaches c env x u ∧ stepAt c env x s = some y ∧ s ≠ .terminate ∧
      unrecorded (stepEvents x y) ≠ [] ∧ Reaches c env y last ∧
      ((x = u ∧ y = v ∧ s = a) ∨ (y.trace.size ≤ i ∧ Reaches c env y u)) := by
  induction path with
  | refl =>
    have he := StrandTrace.mem_events X.fresh X.seen
    obtain ⟨_, listed⟩ := event_access he kind
    exact ⟨_, _, _, .nil _, ⟨rfl, List.prefix_refl _⟩, start, .refl _, X.step, (cause start X.step listed).2.1,
      List.ne_nil_of_mem (clear_mem he (by rw [kind]; rfl)), X.rest, .inl ⟨rfl, rfl, rfl⟩⟩
  | step x y z s step rest ih =>
    by_cases empty : unrecorded (stepEvents x y) = []
    · obtain ⟨r, t, b, silent, trace, reach, path, next, live, vis, suffix, pos⟩ := ih X (start.tail step)
      exact ⟨r, t, b, .cons (openOrdersAllowEveryStep _ _ c env _ _ _ step) empty silent,
        ⟨trace.1.trans (quiet_trace start step empty),
          (prefix_of_reaches start (.step _ _ _ _ step (.refl _))).trans trace.2⟩, reach, path, next, live, vis, suffix, pos⟩
    have live : s ≠ .terminate := by
      rintro rfl
      exact StepSquare.stops step (still rest X.step)
    have le := (prefix_of_reaches (start.tail step) rest).length_le
    simp only [Array.length_toList] at le
    exact ⟨x, y, s, .nil _, ⟨rfl, List.prefix_refl _⟩, start, .step _ _ _ _ step rest, step, live, empty,
      reaches_append rest (.step _ _ _ _ X.step X.rest), .inr ⟨Nat.le_trans le X.fresh, rest⟩⟩

private theorem source (step : stepAt c env m a = some p) (mem : e ∈ stepEvents m p) :
    e.strand = a.concerns ∧ e.byHost = DeterminismSteps.ofHost a := by
  obtain ⟨es, tr, all⟩ := (DeterminismSteps.grown step).trace
  rw [StepCounts.stepEvents_append tr] at mem
  exact all e mem

private theorem commonSource (left : Reaches c env (Machine.start c) m)
    (right : Reaches c env (Machine.start c) n)
    (same : unrecorded m.trace.toList = unrecorded n.trace.toList)
    (x : stepAt c env m a = some p) (y : stepAt c env n b = some q)
    (la : a ≠ .terminate) (lb : b ≠ .terminate)
    (vx : unrecorded (stepEvents m p) ≠ []) (vy : unrecorded (stepEvents n q) ≠ [])
    (px : Reaches c env p last) (qy : Reaches c env q last) : a = b := by
  obtain ⟨xs, hx⟩ := prefix_of_reaches (left.tail x) px
  obtain ⟨ys, hy⟩ := prefix_of_reaches (right.tail y) qy
  replace hx := congrArg unrecorded hx
  replace hy := congrArg unrecorded hy
  rw [ReorderItems.trace_step left x, unrecorded_append, unrecorded_append, same, List.append_assoc] at hx
  rw [ReorderItems.trace_step right y, unrecorded_append, unrecorded_append, List.append_assoc] at hy
  have eq := List.append_cancel_left (hx.trans hy.symm)
  obtain ⟨d, ds, hd⟩ := List.exists_cons_of_ne_nil vx
  obtain ⟨f, fs, hf⟩ := List.exists_cons_of_ne_nil vy
  rw [hd, hf, List.cons_append, List.cons_append] at eq
  obtain rfl := (List.cons.inj eq).1
  obtain ⟨e₁, he₁, c₁⟩ := mem_unrecorded (x := d) (by rw [hd]; exact List.mem_cons_self)
  obtain ⟨e₂, he₂, c₂⟩ := mem_unrecorded (x := d) (by rw [hf]; exact List.mem_cons_self)
  have A₁ := source x he₁
  have B₁ := source y he₂
  have A : d.strand = a.concerns ∧ d.byHost = DeterminismSteps.ofHost a := by rw [← c₁]; exact A₁
  have B : d.strand = b.concerns ∧ d.byHost = DeterminismSteps.ofHost b := by rw [← c₂]; exact B₁
  have ids := A.1.symm.trans B.1
  have host := A.2.symm.trans B.2
  cases a <;> cases b <;> simp_all only [StepSource.concerns, DeterminismSteps.ofHost,
    ne_eq, not_true_eq_false, reduceCtorEq]

private theorem sameTrace (px : p.trace.toList <+: last.trace.toList)
    (qy : q.trace.toList <+: last.trace.toList)
    (length : (unrecorded p.trace.toList).length = (unrecorded q.trace.toList).length) :
    unrecorded p.trace.toList = unrecorded q.trace.toList := by
  have pre {l l' : List Event} (h : l <+: l') : unrecorded l <+: unrecorded l' := by
    obtain ⟨r, rfl⟩ := h
    exact ⟨unrecorded r, (unrecorded_append _ _).symm⟩
  rcases List.prefix_or_prefix_of_prefix (pre px) (pre qy) with h | h
  · exact h.eq_of_length length
  · exact (h.eq_of_length length.symm).symm

/-- Of two prefixes of one trace that differ in window records alone, the
longer goes on with window records. -/
private theorem onlyRecords {l l' : List Event} (h : l <+: l') (same : unrecorded l' = unrecorded l) :
    ∃ es, l' = l ++ es ∧ unrecorded es = [] := by
  obtain ⟨es, rfl⟩ := h
  rw [unrecorded_append] at same
  exact ⟨es, rfl, List.append_right_eq_self.mp same⟩

/-- Window records make no race. -/
theorem sameFree (px : p.trace.toList <+: last.trace.toList) (qy : q.trace.toList <+: last.trace.toList)
    (same : unrecorded p.trace.toList = unrecorded q.trace.toList) (free : ¬ Race q.trace) : ¬ Race p.trace := by
  intro race
  rcases List.prefix_or_prefix_of_prefix px qy with h | h
  · exact free (race_of_prefix race h)
  · obtain ⟨es, eq, quiet⟩ := onlyRecords h same
    refine free (race_of_append race eq fun e he x kind => ?_)
    obtain ⟨b, window⟩ := silent_kind quiet he
    cases window.symm.trans kind

/-- An event that is no window record is within every prefix that has as
many of the others. -/
private theorem within (px : p.trace.toList <+: last.trace.toList) (qy : q.trace.toList <+: last.trace.toList)
    (same : unrecorded p.trace.toList = unrecorded q.trace.toList) (seen : p.trace[i]? = some e)
    (kind : e.kind = .access acc) : i < q.trace.size := by
  apply Nat.lt_of_not_ge
  intro le
  have lt := (Array.getElem?_eq_some_iff.mp seen).1
  rcases List.prefix_or_prefix_of_prefix px qy with h | h
  · have short := h.length_le
    simp only [Array.length_toList] at short
    omega
  · obtain ⟨es, eq, quiet⟩ := onlyRecords h same
    rw [← Array.getElem?_toList, eq, List.getElem?_append_right (by simpa using le)] at seen
    obtain ⟨b, window⟩ := silent_kind quiet (List.mem_of_getElem? seen)
    cases window.symm.trans kind

/-- Only the reference cut needs to be known race-free. Its earlier
prefixes justify every exchange until the block containing i. -/
private theorem align (I : Inputs c env) (X : Cut c env last i e u v a)
    (Y : Cut c env last i e w z b) (kind : e.kind = .access acc) (free : ¬ Race w.trace)
    (left : Reaches c env (Machine.start c) m) (right : Reaches c env (Machine.start c) n)
    (xs : Reaches c env m u) (ys : Reaches c env n w)
    (same : unrecorded m.trace.toList = unrecorded n.trace.toList) (meet : Meet c env m n)
    (fuel : Nat) (bound : i < m.trace.size + fuel) :
    a = b ∧ unrecorded u.trace.toList = unrecorded w.trace.toList ∧
      unrecorded v.trace.toList = unrecorded z.trace.toList ∧ Compared c env acc.place.root u w := by
  induction fuel generalizing m n with
  | zero =>
    have le := (prefix_of_reaches left xs).length_le
    simp only [Array.length_toList] at le
    exact absurd (Nat.le_trans le X.fresh) (Nat.not_le_of_lt bound)
  | succ fuel ih =>
    obtain ⟨x, x', s, sx, tx, rx, xu, step, live, vis, post, pos⟩ := firstBlock X kind left xs
    obtain ⟨y, y', t, sy, ty, ry, yw, next, active, nonempty, tail, loc⟩ := firstBlock Y kind right ys
    have equal := tx.1.trans (same.trans ty.1.symm)
    have xl := prefix_of_reaches (rx.tail step) post
    have yl := prefix_of_reaches (ry.tail next) tail
    have fy : ¬ Race y.trace := fun h => free (race_of_prefix h (prefix_of_reaches ry yw))
    have fx : ¬ Race x.trace := sameFree ((prefix_of_reaches rx (.step _ _ _ _ step (.refl _))).trans xl)
      ((prefix_of_reaches ry (.step _ _ _ _ next (.refl _))).trans yl) equal fy
    have al := sx.advance I (reaches_unordered left) (reaches_unordered right) (fun h => fx (race_of_prefix h tx.2)) meet
    have pair := sy.advance I (reaches_unordered right) (reaches_unordered rx) (fun h => fy (race_of_prefix h ty.2)) al.symm
    obtain rfl := commonSource rx ry equal step next live active vis nonempty post tail
    obtain ⟨blocks, _, reads, more⟩ := pair.symm.visible I (reaches_unordered rx)
      (reaches_unordered ry) fx fy (openOrdersAllowEveryStep _ _ c env _ _ _ step)
      (openOrdersAllowEveryStep _ _ c env _ _ _ next) live vis nonempty
    have lengths := congrArg List.length blocks.1
    simp only [List.length_map] at lengths
    have dx := congrArg List.length (ReorderItems.trace_step rx step)
    simp only [List.length_append, Array.length_toList] at dx
    have traces := sameTrace xl yl (by
      rw [ReorderItems.trace_step rx step, ReorderItems.trace_step ry next, unrecorded_append, unrecorded_append,
        List.length_append, List.length_append, equal, lengths])
    rcases pos with ⟨rfl, rfl, rfl⟩ | ⟨le, rest⟩ <;>
      rcases loc with ⟨rfl, rfl, rfl⟩ | ⟨le', rest'⟩
    · exact ⟨rfl, equal, traces, reads e (StrandTrace.mem_events X.fresh X.seen) _
        (StepsPass.names_access kind rfl)⟩
    · exact absurd (within xl yl traces X.seen kind) (Nat.not_lt.mpr le')
    · exact absurd (within yl xl traces.symm Y.seen kind) (Nat.not_lt.mpr le)
    · refine ih (rx.tail step) (ry.tail next) rest rest' traces (more (still rest X.step)) ?_
      have positive : 0 < (stepEvents x x').length := List.length_pos_iff.mpr fun none_ => vis (by rw [none_]; rfl)
      have longer := tx.2.length_le
      simp only [Array.length_toList] at longer
      omega

theorem Cut.alignWith (X : Cut c env last i e u v a) (I : Inputs c env)
    (Y : Cut c env last i e w z b) (kind : e.kind = .access acc) (free : ¬ Race w.trace) :
    a = b ∧ unrecorded u.trace.toList = unrecorded w.trace.toList ∧
      unrecorded v.trace.toList = unrecorded z.trace.toList ∧ Compared c env acc.place.root u w :=
  align I X Y kind free (.refl _) (.refl _) X.reach Y.reach rfl
    ⟨_, _, .nil _, .nil _, .refl _⟩ (i + 1) (by omega)

end Kernel.AccessComparison
