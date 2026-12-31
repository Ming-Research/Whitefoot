module

public import Whitefoot.CallProof.MemberTrace
public import Whitefoot.ConcurrencyProof.HandleOrder
public import Whitefoot.ConcurrencyProof.SilentReplay
public import Whitefoot.OpenOrders

/-! # Matching visible turns up to a designated event -/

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
    a = b ∧ u.trace = w.trace ∧ v.trace = z.trace ∧
      u.strand? a.concerns = w.strand? a.concerns ∧
      u.counts (u.originOf a.concerns) = w.counts (u.originOf a.concerns) ∧
      Meet c env u w ∧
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
    obtain ⟨blocks, _, actor, counts, reads, more⟩ := pair.symm.visible I (reaches_unordered rx)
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
    · exact ⟨rfl, equal, traces, actor, counts, pair.symm, reads e (StrandTrace.mem_events X.fresh X.seen)⟩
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
  obtain ⟨src, before, after, _, _, _, reads⟩ := align I X Y (cause X.reach X.step left).2.1
    (cause Y.reach Y.step right).2.1 free (.refl _) (.refl _) X.reach Y.reach rfl
    ⟨_, _, .nil _, .nil _, .refl _⟩ (i + 1) (by omega)
  exact ⟨src, before, after, reads _ (StepsPass.names_access kind rfl)⟩

/-- A taken member gives a visible turn without requiring the child
to have stepped. Its strand is fresh just before this launch. -/
private theorem launch_event {ms : Nat → Machine P} {p j : Nat} {st : Strand P} {g : Frame P}
    {xs : List (P × List (String × Held))} {cs : List Cell} {next : P} {y : StrandId} {k : MemberKey}
    (L : MemberLaunch c env ms p j st g xs cs next y k) :
    ∃ i e, AtTurn ms j i e := by
  have inv := FrameStep.inv_reaches L.begins.begins.running.1 (FrameStep.inv_start c)
  have fresh : (ms j).strand? y = none := by
    rw [L.id]
    exact FrameSample.freshStrand inv _ (Nat.le_add_right _ _)
  have other : y ≠ st.id := by
    intro eq
    rw [eq, L.site.1] at fresh
    cases fresh
  obtain ⟨child, look⟩ := L.child
  have changed : (ms (j + 1)).strand? y ≠ (ms j).strand? y := by
    rw [look, fresh]
    simp
  have step : stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) := L.begins.begins.step
  obtain ⟨e, he, _⟩ := ((FrameStep.stepAt_rel inv step).strands y other changed).2
  obtain ⟨i, low, seen⟩ := HandleOrder.step_index he
  exact ⟨i, e, low, seen⟩

/-- Find the chosen launch on the requested run by an event index.
Only the chosen launch needs a race-free predecessor. The starter's
count distinguishes successive visits to the same source point. -/
theorem compareLaunches (I : Inputs c env) (sites : SitesAnyStore (P := P) c)
    {xs ys : Nat → Machine P} {p q j l : Nat} {s t : Strand P} {f g : Frame P}
    {as bs : List (P × List (String × Held))} {cs ds : List Cell} {r h : P}
    {y : StrandId} {k : MemberKey}
    (x : RunTo c env xs p) (z : RunTo c env ys q) (same : xs p = ys q)
    (L : MemberLaunch c env xs p j s f as cs r y k)
    (R : MemberLaunch c env ys q l t g bs ds h y k) (free : ¬ Race (ys l).trace) :
    s = t ∧ f = g ∧ (xs j).counts k.origin = (ys l).counts k.origin ∧
      (xs j).trace = (ys l).trace ∧ (xs (j + 1)).trace = (ys (l + 1)).trace ∧
      Meet c env (xs j) (ys l) := by
  obtain ⟨i, e, recorded⟩ := launch_event R
  have seen : (xs p).trace[i]? = some e := by rw [same]; exact recorded.endpoint z R.begins.lt
  have low := Nat.le_trans (HandlePlaces.start_size R.begins.begins.running.1) recorded.fresh
  obtain ⟨u, lt, at_⟩ := turn_of_event x seen (fun bad => Nat.not_lt_of_ge low (StrandTrace.inside bad))
  obtain ⟨src, step⟩ := x.2 u lt
  have first : stepAt c env (ys l) (.strand t.id) = some (ys (l + 1)) := R.begins.begins.step
  have host := (source step (StrandTrace.mem_events at_.fresh at_.seen)).2.symm.trans
    (source first (StrandTrace.mem_events recorded.fresh recorded.seen)).2
  have live : src ≠ .terminate := by
    rintro rfl
    cases host
  have X : Cut c env (xs p) i e (xs u) (xs (u + 1)) src :=
    ⟨x.started (Nat.le_of_lt lt), step, x.reaches lt (Nat.le_refl _), at_.fresh, at_.seen⟩
  have Y : Cut c env (xs p) i e (ys l) (ys (l + 1)) (.strand t.id) :=
    ⟨R.begins.begins.running.1, first, by rw [same]; exact z.reaches R.begins.lt (Nat.le_refl _),
      recorded.fresh, recorded.seen⟩
  obtain ⟨eq, before, after, actor, count, meet, _⟩ := align I X Y live (by simp) free
    (.refl _) (.refl _) X.reach Y.reach rfl ⟨_, _, .nil _, .nil _, .refl _⟩ (i + 1) (by omega)
  subst src
  have look : (xs u).strand? t.id = some t := actor.trans R.site.1
  obtain ⟨_, pending, mode, ⟨fs, frames⟩, store, evs, row⟩ := R.site
  have site : AtSite c (xs u) t g bs ds h :=
    ⟨look, pending, mode, ⟨fs, frames⟩, sites _ _ _ _ _ _ _ _ _ row _⟩
  change (xs u).counts ((xs u).originOf t.id) = (ys l).counts ((xs u).originOf t.id) at count
  rw [FrameSample.originOf_top look frames, ← R.origin] at count
  have number : ((xs u).counts k.origin).sites = k.site := by
    rw [count, R.origin]
    exact R.count.symm
  have index := (launch_index x lt site step L R.origin.symm number).1
  subst u
  obtain ⟨actorEq, frameEq⟩ := LaunchViews.atSite_unique (x.started (Nat.le_of_lt lt)) L.site site
    (L.origin.symm.trans R.origin)
  exact ⟨actorEq, frameEq, count, before, after, meet⟩

#print axioms compareLaunches

end Kernel.AccessComparison
