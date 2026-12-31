module

public import Whitefoot.ConcurrencyProof.StepCounts
public import Whitefoot.OpenOrders
public import Whitefoot.OwnProofs.Common
public import Whitefoot.WalkSafe

/-!
# The orders an execution took, read back from its trace (#832)

An execution with every order open takes its ordered effects in some order,
and its trace has an event for each, with the origin of the strand's running
activation as the step began (`orderedEvents`, `orderedOrigins`). At every
machine such an execution reaches, each count the machine keeps of its
ordered effects is the number of their events in the trace (`Counted`). So
the inputs whose orders list the origins of those events (`Env.readBack`)
name, at the place each step's effects take, the origin the step's turn asks
for, and the execution is one under those inputs (`readsBack`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.StepOrders

open StepCounts

variable {C P : Type} [Code C P] {c : C} {env : Env} {m m' b : Machine P} {es : List Effect} {y : StrandId}

/-! ## The ordered events of a step -/

/-- Of each kind of ordered effect, a step adds to the trace as many events as
it takes effects, each with the origin its strand had before the step. -/
theorem orderedEvents (t : Tally y m b es) :
    ∃ new, b.trace.toList = m.trace.toList ++ new ∧ ∀ x, x ≠ .inner →
      new.countP (ordered x) = es.count x ∧
      ∀ e ∈ new, ordered x e = true → e.strand = y ∧ e.origin = m.originOf y := by
  obtain ⟨new, tr, f, o⟩ := t.events
  have own : Effect.inner ∉ new.flatMap fun e => effectsOf e.kind := by
    rw [f]
    exact t.own
  exact ⟨new, tr, fun x hx => ⟨(events_count own hx).trans (by rw [f]), fun e he q =>
    o e he (ordered_effects (fun z => own (List.mem_flatMap.mpr ⟨e, he, z⟩)) hx q)⟩⟩

/-- The host's production takes the turn of the strand it produces for. -/
theorem produced_turn {s : StrandId} (ok : produceStep env m s = some m') :
    stepInTurn env m s [.host] = true := by
  unfold produceStep at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i cond
  simp only [Bool.and_eq_true] at cond
  exact cond.2

/-- What a step of any source but the host's termination takes: effects that
its events name, in the turn of the strand it concerns. -/
theorem stepTally {s : StepSource} (hr : m.record = true) (step : stepAt c env m s = some m')
    (no : s ≠ .terminate) :
    ∃ b es, m' = commit b es ∧ Tally s.concerns m b es ∧ m.ended = none ∧
      stepInTurn env m s.concerns es = true := by
  cases s with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨b, es, raw⟩ := stepBy_next step
    simp only [stepBy, raw] at step
    split at step
    · rename_i turn
      cases step
      exact ⟨b, es, rfl, strandTally hr raw, (stepStrand_next_shape raw).1, turn⟩
    · cases step
  | host s =>
    simp only [stepAt] at step
    split at step
    · rename_i may
      obtain ⟨b, e, t⟩ := produceTally hr step
      simp only [Machine.hostMay, Bool.and_eq_true] at may
      exact ⟨b, _, e, t, Option.isNone_iff_eq_none.mp may.1, produced_turn step⟩
    · cases step
  | terminate => exact absurd rfl no

/-- The ends of an object's handles that a strand's step takes as effects are
the ends its events name. -/
theorem handleEnds {s : StrandId} (reach : Reaches c env (Machine.start c) m)
    (raw : stepStrand c env m s = .next b es) (o : ObjId) :
    (stepEvents m (commit b es)).countP (fun e => e.kind == .handleEnd o) = es.count (.handleEnd o) := by
  have hr := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨new, tr, each⟩ := orderedEvents (strandTally hr raw)
  rw [stepEvents_append (n := commit b es) tr]
  exact (each (.handleEnd o) (by simp)).1

/-- An ordered event a step makes, of any source but the host's termination,
has the origin that the strand the step concerns had before the step. -/
theorem orderedOrigins {s : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m s = some m') (no : s ≠ .terminate) {e : Event} (he : e ∈ stepEvents m m')
    {x : Effect} (hx : x ≠ .inner) (q : ordered x e = true) :
    e.strand = s.concerns ∧ e.origin = m.originOf s.concerns := by
  have hr := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  obtain ⟨b, es, rfl, t, _⟩ := stepTally hr step no
  obtain ⟨new, tr, each⟩ := orderedEvents t
  rw [stepEvents_append (n := commit b es) tr] at he
  exact (each x hx).2 e he q

/-! ## The counts and the trace -/

/-- Each count of ordered effects is the number of their events in the trace;
the ends are counted while the execution has not ended, since the host's
termination makes an event of its own. -/
structure Counted (m : Machine P) : Prop where
  record : m.record = true
  shared : m.shared = m.trace.toList.countP (ordered .shared)
  host : m.hostDone = m.trace.toList.countP (ordered .host)
  ends : m.ended = none → m.ends = m.trace.toList.countP (ordered .ending)
  handles : ∀ o, endedOf m o = m.trace.toList.countP (ordered (.handleEnd o))

/-- The start makes no ordered effect: its events create and share objects and
bind references. -/
theorem start_unordered (c : C) (x : Effect) :
    (Machine.start c : Machine P).trace.toList.countP (ordered x) = 0 := by
  refine List.countP_eq_zero.mpr fun e he => ?_
  obtain ⟨_, _, _, ⟨_, _, _, k | k⟩ | ⟨_, _, _, _, _, k⟩⟩ := Machine.start_event he <;>
    cases x <;> simp [ordered, Event.shared, Event.host, k]

/-- No handle has ended at the start. -/
theorem start_endedOf (c : C) (o : ObjId) : endedOf (Machine.start c : Machine P) o = 0 := by
  cases h : (Machine.start c : Machine P).obj? o with
  | none => simp [endedOf, h]
  | some b =>
    obtain ⟨_, _, _, _, rfl⟩ := Machine.start_obj?_some h
    exact endedOf_of h

theorem counted_start (c : C) : Counted (Machine.start c : Machine P) :=
  ⟨rfl, (start_unordered c _).symm, (start_unordered c _).symm, fun _ => (start_unordered c _).symm,
    fun o => (start_endedOf c o).trans (start_unordered c _).symm⟩

theorem Counted.commit (h : Counted m) (t : Tally y m b es) (live : m.ended = none) :
    Counted (Kernel.commit b es) := by
  obtain ⟨new, tr, each⟩ := orderedEvents t
  have sum : ∀ x, x ≠ .inner → (Kernel.commit b es).trace.toList.countP (ordered x) =
      m.trace.toList.countP (ordered x) + es.count x := by
    intro x hx
    show b.trace.toList.countP (ordered x) = _
    rw [tr, List.countP_append, (each x hx).1]
  refine ⟨t.record.trans h.record, ?_, ?_, fun _ => ?_, fun o => ?_⟩
  · exact (congrArg (· + es.count .shared) (t.shared.trans h.shared)).trans (sum _ (by simp)).symm
  · exact (congrArg (· + es.count .host) (t.host.trans h.host)).trans (sum _ (by simp)).symm
  · exact (congrArg (· + es.count .ending) (t.ends.trans (h.ends live))).trans (sum _ (by simp)).symm
  · exact (t.objects o).trans ((congrArg (· + es.count (.handleEnd o)) (h.handles o)).trans
      (sum _ (by simp)).symm)

theorem Counted.step {s : StepSource} (h : Counted m) (step : stepAt c env m s = some m') :
    Counted m' ∧ ∃ new, m'.trace.toList = m.trace.toList ++ new := by
  by_cases no : s = .terminate
  · subst no
    simp only [stepAt] at step
    split at step
    · obtain ⟨status, tr, shared, host, _, record, objects, ended⟩ := terminated h.record step
      refine ⟨⟨record.trans h.record, ?_, ?_, fun e => ?_, fun o => ?_⟩, _, tr⟩
      · rw [tr, List.countP_append, shared, h.shared]
        rfl
      · rw [tr, List.countP_append, host, h.host]
        rfl
      · rw [ended] at e
        cases e
      · rw [tr, List.countP_append, endedOf_same objects o, h.handles o]
        rfl
    · cases step
  · obtain ⟨b, es, rfl, t, live, _⟩ := stepTally h.record step no
    obtain ⟨new, tr, _⟩ := orderedEvents t
    exact ⟨h.commit t live, new, tr⟩

/-! ## The step under the orders read back -/

/-- An entry of a list's middle part, all of whose entries name one strand,
gives that strand its turn. -/
theorem named {xs ys zs : List StrandId} {o : StrandId} {n k : Nat} (hn : n = xs.length)
    (all : ∀ z ∈ ys, z = o) (hk : k < ys.length) : namesNext o ((xs ++ ys ++ zs)[n + k]?) = true := by
  subst hn
  have at' : (xs ++ ys ++ zs)[xs.length + k]? = some ys[k] := by
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  rw [at', all _ (List.getElem_mem hk)]
  exact beq_self_eq_true o

/-- A step in turn with every order open is in turn under the orders read back
from the trace that holds its events. -/
theorem turn_readBack (h : Counted m) (t : Tally y m b es) (live : m.ended = none)
    (opened : stepInTurn env.unordered m y es = true) (tail : Inputs) :
    stepInTurn (env.readBack b.trace.toList tail) m y es = true := by
  obtain ⟨new, tr, each⟩ := orderedEvents t
  unfold stepInTurn at opened ⊢
  rw [List.all_eq_true] at opened ⊢
  intro i hi
  have was := opened i hi
  split
  · rename_i x hx
    simp only [hx] at was
    have lt := count_take_lt hx
    generalize (es.take i).count x = k at lt was ⊢
    have lists : ∀ zs, x ≠ .inner → ∀ n, n = m.trace.toList.countP (ordered x) →
        namesNext (m.originOf y)
          (((b.trace.toList.filter (ordered x)).map (·.origin) ++ zs)[n + k]?) = true := by
      intro zs hx n hn
      rw [tr, List.filter_append, List.map_append]
      refine named ?_ ?_ ?_
      · rw [List.length_map, ← List.countP_eq_length_filter]
        exact hn
      · intro z hz
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hz
        obtain ⟨he, q⟩ := List.mem_filter.mp he
        exact ((each x hx).2 e he q).2
      · rw [List.length_map, ← List.countP_eq_length_filter, (each x hx).1]
        exact lt
    cases x with
    | inner => rfl
    | shared => exact lists _ (by simp) _ h.shared
    | host =>
      simp only [inTurn, Bool.and_eq_true] at was ⊢
      exact ⟨lists _ (by simp) _ h.host, was.2⟩
    | handleEnd o =>
      simp only [inTurn]
      split
      · rename_i ob found
        exact lists _ (by simp) _ ((endedOf_of found).symm.trans (h.handles o))
      · rfl
    | ending => exact lists _ (by simp) _ (h.ends live)
  · rfl

theorem not_exhausted (no : NoExhaustion env) (m : Machine P) : m.exhausted env = false := by
  unfold Machine.exhausted
  rw [List.any_eq_false]
  intro x _
  simp [no x.id x.steps]

theorem stepBy_of_turn {env' : Env} {s : StrandId} (same : env'.unordered = env.unordered)
    (calm : m.exhausted env' = false) (raw : stepStrand c env.unordered m s = .next b es)
    (turn : stepInTurn env' m s es = true) : stepBy c env' m s = some (commit b es) := by
  unfold stepBy
  rw [stepStrand_unordered_of_not_exhausted calm, same, raw]
  dsimp only
  rw [ite_eq_left turn]

theorem produceStep_of_turn {env' : Env} {s : StrandId}
    (outcome : env'.inputs.hostOutcome = env.inputs.hostOutcome)
    (written : env'.inputs.hostWrites = env.inputs.hostWrites)
    (turn : stepInTurn env' m s [.host] = true) (h : produceStep env.unordered m s = some m') :
    produceStep env' m s = some m' := by
  cases hst : m.strand? s with
  | none => simp [produceStep, hst] at h
  | some st =>
    cases hm : st.mode with
    | host k dest writes next produced =>
      cases produced with
      | some _ => simp [produceStep, hst, hm] at h
      | none =>
        simp only [produceStep, hst, hm] at h ⊢
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          rw [ite_eq_left (by simp only [Bool.and_eq_true]; exact ⟨hc.1, turn⟩), outcome, written]
          exact h
        · cases h
    | _ => simp [produceStep, hst, hm] at h

/-- A step with every order open is the same step under the orders read back
from the trace after it. -/
theorem stepAt_readBack {s : StepSource} (no : NoExhaustion env) (h : Counted m)
    (step : stepAt c env.unordered m s = some m') (tail : Inputs) :
    stepAt c (env.readBack m'.trace.toList tail) m s = some m' := by
  have calm : m.exhausted (env.readBack m'.trace.toList tail) = false := not_exhausted (fun s n => no s n) m
  have may : m.hostMay (env.readBack m'.trace.toList tail) = m.hostMay env.unordered := by
    simp only [Machine.hostMay, calm, exhausted_unordered]
  cases s with
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨b, es, raw⟩ := stepBy_next step
    simp only [stepBy, raw] at step
    split at step
    · rename_i turn
      cases step
      exact stepBy_of_turn (env := env) rfl calm raw
        (turn_readBack h (strandTally h.record raw) (stepStrand_next_shape raw).1 turn tail)
    · cases step
  | host s =>
    obtain ⟨b, es, e, t, live, _⟩ := stepTally h.record step (by simp)
    simp only [stepAt] at step ⊢
    rw [may]
    split at step
    · rename_i open'
      obtain ⟨b', e', t'⟩ := produceTally h.record step
      rw [ite_eq_left open']
      refine produceStep_of_turn (env := env) rfl rfl ?_ step
      have turn := turn_readBack h t' live (produced_turn step) tail
      rw [e']
      exact turn
    · cases step
  | terminate =>
    simp only [stepAt] at step ⊢
    rw [may]
    exact step

/-- The entries that later events add before the ones that follow. -/
def later (new : List Event) (tail : Inputs) : Inputs :=
  { tail with
    hostOrder := (new.filter Event.host).map (·.origin) ++ tail.hostOrder,
    sharedOrder := (new.filter Event.shared).map (·.origin) ++ tail.sharedOrder,
    handleEndOrder := fun o => (new.filter fun e => e.kind == .handleEnd o).map (·.origin) ++
      tail.handleEndOrder o,
    firstEnd := (new.filter fun e => e.kind == .ended).map (·.origin) ++ tail.firstEnd }

theorem readBack_append (env : Env) (t new : List Event) (tail : Inputs) :
    env.readBack (t ++ new) tail = env.readBack t (later new tail) := by
  simp only [Env.readBack, later, List.filter_append, List.map_append, List.append_assoc]

/-- An execution with every order open keeps its counts by its trace, and is
one under the orders its trace gives. -/
theorem readsBack (no : NoExhaustion env) (reach : Reaches c env.unordered (Machine.start c) m) :
    Counted m ∧ ∀ tail, Reaches c (env.readBack m.trace.toList tail) (Machine.start c) m := by
  refine reaches_invariant (fun m => Counted m ∧
    ∀ tail, Reaches c (env.readBack m.trace.toList tail) (Machine.start c) m)
    ⟨counted_start c, fun _ => .refl _⟩ ?_ reach
  intro m m' s _ h step
  obtain ⟨counted, new, tr⟩ := h.1.step step
  refine ⟨counted, fun tail => ?_⟩
  have before := h.2 (later new tail)
  rw [← readBack_append, ← tr] at before
  exact before.tail (stepAt_readBack no h.1 step tail)

end Kernel.StepOrders
