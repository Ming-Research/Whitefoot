module

public import Whitefoot.ConcurrencyProof.AlikeProof
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.SafetyMachine

/-!
# What a step keeps of one machine, for part L1's determinism

Four statements `inputsDetermineContexts_of` rests on (`Determinism.lean`): a
step adds events of its own source alone, leaves completed what has
completed, and only adds to the counts of ordered effects, and two steps that
end the execution within the orders are of one source.

The first three come from one relation of the machine a step is taken from to
each machine it builds (`Grown`), kept by every operation a step is made of.
The walk is the one of `StepCongr.lean`, with a machine compared to itself
(`selfCongr`). The last also reads that no two strands run in one origin
(`StrandOrigins.lean`), since the order of host effects names origins.
-/

@[expose] public section


namespace Kernel
namespace DeterminismSteps

open StepCongr FrameStep AlikeProof

variable {C P : Type} {a m n : Machine P} {s : StrandId} {byHost : Bool}

/-- What a step that concerns strand `s` keeps of the machine `a` it is taken
from, in the machine `m` it has built so far: the events it added are of `s`
and made by the host or not as `byHost` says; every other strand's record is
as it was; and no count of ordered effects is lower, those of each object
included. -/
structure Grown (s : StrandId) (byHost : Bool) (a m : Machine P) : Prop where
  trace : ∃ es, m.trace.toList = a.trace.toList ++ es ∧ ∀ e ∈ es, e.strand = s ∧ e.byHost = byHost
  others : ∀ x, x ≠ s → ∀ st, a.strand? x = some st → m.strand? x = some st
  shared : a.shared ≤ m.shared
  hostDone : a.hostDone ≤ m.hostDone
  ends : a.ends ≤ m.ends
  objects : ∀ o ob, a.obj? o = some ob → ∃ ob', m.obj? o = some ob' ∧ ob.ended ≤ ob'.ended

theorem Grown.refl (s : StrandId) (byHost : Bool) (a : Machine P) : Grown s byHost a a where
  trace := ⟨[], (List.append_nil _).symm, fun _ h => by cases h⟩
  others _ _ _ h := h
  shared := Nat.le_refl _
  hostDone := Nat.le_refl _
  ends := Nat.le_refl _
  objects _ ob h := ⟨ob, h, Nat.le_refl _⟩

theorem Grown.emit (h : Grown s false a m) (ks : List EvKind) : Grown s false a (m.emit s ks) := by
  by_cases hr : m.record = true
  · rw [emit_eq m s ks hr]
    obtain ⟨es, he, hs⟩ := h.trace
    refine { h with trace := ⟨es ++ emitted m s ks, ?_, ?_⟩ }
    · show (m.trace ++ (emitted m s ks).toArray).toList = _
      rw [trace_toList_append, he, List.append_assoc]
    · intro e mem
      rcases List.mem_append.mp mem with old | new
      · exact hs e old
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp new
        exact ⟨rfl, rfl⟩
  · have eq : m.emit s ks = m.noteBindings ks := ite_eq_right hr
    rw [eq]
    exact { h with }

theorem Grown.set (h : Grown s byHost a m) {st : Strand P} (hid : st.id = s) :
    Grown s byHost a (m.setStrand st) :=
  { h with
    others := fun x ne y hy => (strand?_setStrand_other m (by rw [hid]; exact ne)).trans (h.others x ne y hy) }

theorem Grown.commits (h : Grown s byHost a m) (es : List Effect) : Grown s byHost a (commit m es) :=
  { h with
    shared := Nat.le_trans h.shared (Nat.le_add_right _ _)
    hostDone := Nat.le_trans h.hostDone (Nat.le_add_right _ _)
    ends := Nat.le_trans h.ends (Nat.le_add_right _ _) }

theorem Grown.setObj (h : Grown s byHost a m) {o : ObjId} {old v : Obj} (found : m.obj? o = some old)
    (le : old.ended ≤ v.ended) : Grown s byHost a (m.setObj o v) :=
  { h with
    objects := fun i ob hi => by
      obtain ⟨ob', h', l⟩ := h.objects i ob hi
      rw [obj?_set, h']
      by_cases e : i = o
      · subst e
        have same : old = ob' := Option.some.inj (found.symm.trans h')
        subst same
        exact ⟨v, by simp, Nat.le_trans l le⟩
      · exact ⟨ob', by simp [e], l⟩ }

theorem Grown.newObj (h : Grown s byHost a m) (o : ObjId) (v : Obj) (w : Owned → List ObjId) :
    Grown s byHost a { m with objects := m.objects ++ [(o, v)], walks := m.walks ++ [(o, w)] } :=
  { h with
    objects := fun i ob hi => by
      obtain ⟨ob', h', l⟩ := h.objects i ob hi
      refine ⟨ob', ?_, l⟩
      show ((m.objects ++ [(o, v)]).find? (·.1 == i)).map (·.2) = some ob'
      have h' : (m.objects.find? (·.1 == i)).map (·.2) = some ob' := h'
      cases hf : m.objects.find? (·.1 == i) with
      | none => rw [hf] at h'; cases h'
      | some x =>
        rw [find?_append_some hf]
        rw [hf] at h'
        exact h' }

theorem Grown.push (h : Grown s byHost a m) (st : Strand P) :
    Grown s byHost a { m with strands := m.strands ++ [st] } :=
  { h with
    others := fun x ne y hy =>
      find?_append_some (show m.strands.find? (·.id == x) = some y from h.others x ne y hy) }

/-- The walk over a step with a machine compared to itself. -/
theorem selfCongr (s : StrandId) (a : Machine P) :
    Congr (P := P) s (fun m n => m = n ∧ Grown s false a n) (fun t u => t = u) (fun j k => j = k)
      (fun ws vs => ws = vs) where
  stores := equalStores
  next h := congrArg (· + 1) h
  store h := congrArg Machine.store h.1
  obj h o := congrArg (fun m : Machine P => m.obj? o) h.1
  walk h o := congrArg (fun m : Machine P => m.walk? o) h.1
  counts h x := congrArg (fun m : Machine P => m.counts x) h.1
  lookup {m n} h x := by
    rw [h.1]
    cases n.strand? x with
    | none => exact .absent
    | some st => exact .found st st.steps st.windows rfl rfl
  busy h x o := congrArg (fun m : Machine P => m.strands.any fun y => y.id != x && y.holding.contains o) h.1
  ended h := congrArg Machine.ended h.1
  shared h := congrArg Machine.shared h.1
  hostDone h := congrArg Machine.hostDone h.1
  ends h := congrArg Machine.ends h.1
  withStore {m n t u} h hT := by
    obtain ⟨rfl, g⟩ := h
    subst hT
    exact ⟨rfl, { g with }⟩
  finish {m n} h v := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, { g with }⟩
  setObj {m n} h {o old} found v le := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, g.setObj found le⟩
  newObj {m n} h o v w := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, g.newObj o v w⟩
  setCounts {m n} h x k := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, { g with }⟩
  note {m n} h _ _ _ := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, { g with }⟩
  push {m n} h st _ := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, g.push st⟩
  key {m n} h x := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, { g with }⟩
  set {m n} h {x y} hs hid := by
    obtain ⟨rfl, g⟩ := h
    obtain ⟨_, _, rfl, rfl, rfl⟩ := hs
    exact ⟨rfl, g.set hid⟩
  emit {m n} h ks _ := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, g.emit ks⟩
  emitEnds {m n} h acts := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, g.emit _⟩
  drops {m n} h acts := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, { g with }⟩
  commits {m n} h es := by
    obtain ⟨rfl, g⟩ := h
    exact ⟨rfl, g.commits es⟩

theorem selfRows [Code C P] (s : StrandId) (a : Machine P) (c : C) :
    Rows (P := P) s (fun m n => m = n ∧ Grown s false a n) (fun t u => t = u) (fun j k => j = k)
      (fun ws vs => ws = vs) c c :=
  exactRows (selfCongr s a) (fun h ks => ⟨congrArg (fun m : Machine P => m.emit s ks) h.1, h.2.emit ks⟩)
    (fun h => congrArg Machine.windowMember h.1) (fun h => congrArg Machine.memberWindows h.1) c

/-! ## A step of each source -/

theorem grown_strandStep [Code C P] {c : C} {env : Env} {es : List Effect}
    (step : stepStrand c env m s = .next n es) : Grown s false m n := by
  have h := (selfCongr s m).step (selfRows s m c) ⟨rfl, .refl s false m⟩ env rfl
  rw [step] at h
  cases h with
  | next h => exact h.2

theorem grown_by [Code C P] {c : C} {env : Env} (step : stepBy c env m s = some n) : Grown s false m n := by
  rcases (selfCongr s m).by (selfRows s m c) ⟨rfl, .refl s false m⟩ env rfl with ⟨none, _⟩ | ⟨_, k, h, _, ok⟩
  · rw [none] at step
    cases step
  · rw [ok] at step
    cases step
    exact h.2

theorem Grown.mark (h : Grown s false a m) : Grown s true a (m.markHost a.trace.size) := by
  obtain ⟨es, he, hs⟩ := h.trace
  refine { h with trace := ⟨_, Machine.markHost_append he, ?_⟩ }
  intro e mem
  obtain ⟨e', h', rfl⟩ := List.mem_map.mp mem
  exact ⟨(hs e' h').1, rfl⟩

theorem grown_produce {env : Env} (step : produceStep env m s = some n) : Grown s true m n := by
  rcases (selfCongr s m).production ⟨rfl, .refl s false m⟩ env with
    ⟨none, _⟩ | ⟨_, k, st, _, _, md, h, _, found, _, ok⟩
  · rw [none] at step
    cases step
  · rw [ok] at step
    cases step
    exact (h.2.mark.set (st := { st with mode := md })
      (show st.id = s from StepCongr.found_id found)).commits _

/-- The host's termination leaves every strand's record. -/
theorem terminate_shape {env : Env} (step : terminateStep env m = some n) :
    Grown [] true m n ∧ n.strands = m.strands ∧ terminatesBy env m.hostDone = true := by
  unfold terminateStep at step
  split at step
  · rename_i k status hk
    split at step
    · rename_i le
      cases step
      refine ⟨?_, rfl, by unfold terminatesBy; rw [hk]; exact decide_eq_true le⟩
      apply Grown.commits
      refine { Grown.refl [] true m with trace := ?_ }
      let e : Event := { strand := [], kind := .hostTermination status, origin := [], byHost := true }
      show ∃ es, (if m.record then m.trace.push e else m.trace).toList = _ ∧ _
      cases m.record with
      | false => exact ⟨[], (List.append_nil _).symm, fun _ h => by cases h⟩
      | true =>
        refine ⟨[e], ?_, fun x hx => ?_⟩
        · rw [ite_eq_left rfl, Array.toList_push]
        · rw [List.mem_singleton.mp hx]
          exact ⟨rfl, rfl⟩
    · cases step
  · cases step

/-- Whether a source's step is the host's. -/
def ofHost : StepSource → Bool
  | .strand _ => false
  | _ => true

theorem grown [Code C P] {c : C} {env : Env} {src : StepSource} (step : stepAt c env m src = some n) :
    Grown src.concerns (ofHost src) m n := by
  cases src with
  | strand s => exact grown_by step
  | host s =>
    simp only [stepAt] at step
    split at step
    · exact grown_produce step
    · cases step
  | terminate =>
    simp only [stepAt] at step
    split at step
    · exact (terminate_shape step).1
    · cases step

/-! ## The step that ends the execution -/

theorem open_before [Code C P] {c : C} {env : Env} {src : StepSource} (step : stepAt c env m src = some n) :
    m.ended = none := by
  cases h : m.ended with
  | none => rfl
  | some v =>
    rw [endedTakesNoStep C P c env m src (by rw [h]; rfl)] at step
    cases step

/-- What a strand's step that ends the execution is: a row of a frame of the
strand, which leaves every strand's record, and whose effects are the row's
shared effects and then a host effect. -/
theorem ending_strand [Code C P] {c : C} {env : Env} (step : stepAt c env m (.strand s) = some n)
    (ends : n.ended ≠ none) :
    n.strands = m.strands ∧ ∃ (st : Strand P) (f : Frame P) (callers : List (Frame P)) (eff rest : List Effect),
      m.strand? s = some st ∧ st.frames = f :: callers ∧ eff.count .host = 0 ∧
        stepInTurn env m s (eff ++ .host :: rest) = true ∧ m.hostDone < n.hostDone := by
  have live := open_before step
  rcases endsOnlyByItsSource C P c env m n (.strand s) step live ends with h | ⟨y, callers, ctl, h, row, kind⟩
  · cases h
  cases h
  obtain ⟨st, f, store, evs, found, owes, mode, frames, exec⟩ := row
  have hid : st.id = s := StepCongr.found_id found
  have step : stepBy c env m s = some n := step
  obtain ⟨n', es, raw⟩ := stepBy_next step
  obtain ⟨_, ⟨st', found', active⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl : st = st' := Option.some.inj (found.symm.trans found')
  have grew := (grown_strandStep raw).hostDone
  simp only [stepBy, raw] at step
  split at step
  · rename_i turn
    cases step
    have none : ∀ xs : List Access, (xs.map fun _ => Effect.shared).count .host = 0 := fun xs =>
      List.count_eq_zero.mpr fun mem => by
        obtain ⟨_, _, e⟩ := List.mem_map.mp mem
        cases e
    have row : rowStep c env m { st with steps := st.steps + 1 } = .next n' es := by
      rw [← raw]
      simp only [stepStrand, live, found, active, room, owes, mode, Bool.false_eq_true, ↓reduceIte]
    have row : applyControl env
        ((({ m with store := store } : Machine P).emit st.id (evs.map RowEvent.toEvKind)).noteClaims
          (RowEvent.accesses evs))
        { st with steps := st.steps + 1 } f callers ctl (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) = .next n' es := by
      unfold rowStep at row
      split at row
      · rename_i e
        cases frames.symm.trans e
      · rename_i e
        cases frames.symm.trans e
        split at row
        · rename_i e
          cases exec.symm.trans e
        · rename_i e
          cases exec.symm.trans e
          exact row
    have more : ∀ eff rest : List Effect, es = eff ++ .host :: rest → m.hostDone < (commit n' es).hostDone := by
      intro eff rest e
      show m.hostDone < n'.hostDone + es.count .host
      rw [e, List.count_append, List.count_cons_self]
      omega
    rcases kind with ⟨hs, hc, results, rfl⟩ | ⟨fn, args, status, dest, rfl⟩
    · subst hc
      simp only [applyControl] at row
      split at row
      · cases row
      · split at row
        · cases row
          refine ⟨?_, st, f, [], _, [.ending], found, frames, none _, turn, more _ _ rfl⟩
          show (Machine.emit _ _ _).strands = _
          rw [Machine.emit_strands]
          show (Machine.noteClaims _ _).strands = _
          rw [Machine.noteClaims_strands, Machine.emit_strands]
        · rename_i no
          exact absurd (show (st.id.isEmpty && ([] : List (Frame P)).isEmpty) = true by rw [hid, hs]; rfl) no
    · simp only [applyControl] at row
      split at row
      · cases row
      · cases row
        refine ⟨?_, st, f, callers, _, [.host, .ending], found, frames, none _, turn, more _ _ rfl⟩
        show (Machine.emit _ _ _).strands = _
        rw [Machine.emit_strands]
        show (Machine.noteClaims _ _).strands = _
        rw [Machine.noteClaims_strands, Machine.emit_strands]
  · cases step

/-- The place of the order of host effects that a step which ends the
execution within the orders takes: the host's termination one that
`termination` gives it, a strand's one that names the origin of a frame of
the strand. -/
theorem ending_place [Code C P] {c : C} {env : Env} {src : StepSource} (h : endStep c env m src = some n) :
    (src = .terminate ∧ terminatesBy env m.hostDone = true) ∨
      ∃ (s : StrandId) (st : Strand P) (f : Frame P), src = .strand s ∧ m.strand? s = some st ∧ f ∈ st.frames ∧
        env.inputs.hostOrder[m.hostDone]? = some f.origin ∧ terminatesBy env m.hostDone = false := by
  obtain ⟨step, ends, _, covered, _⟩ := endStep_some.mp h
  have live := open_before step
  rcases endsOnlyByItsSource C P c env m n src step live ends with rfl | ⟨s, _, _, rfl, _⟩
  · refine .inl ⟨rfl, ?_⟩
    simp only [stepAt] at step
    split at step
    · exact (terminate_shape step).2.2
    · cases step
  · obtain ⟨_, st, f, callers, eff, rest, found, frames, zero, turn, more⟩ := ending_strand step ends
    refine .inr ⟨s, st, f, rfl, found, by rw [frames]; exact List.mem_cons_self, ?_⟩
    have here := List.all_eq_true.mp turn eff.length (List.mem_range.mpr (by simp))
    have at' : (eff ++ Effect.host :: rest)[eff.length]? = some .host := by simp
    simp only [at', List.take_left, zero, inTurn, Nat.add_zero, Bool.and_eq_true, Bool.not_eq_true'] at here
    obtain ⟨name, before⟩ := here
    refine ⟨?_, before⟩
    have lt : m.hostDone < env.inputs.hostOrder.length := Nat.lt_of_lt_of_le more covered
    rw [List.getElem?_eq_getElem lt] at name ⊢
    have origin : m.originOf s = f.origin := by
      simp only [Machine.originOf, found, Strand.origin, frames]
    rw [← origin]
    exact congrArg some (beq_iff_eq.mp name)

theorem completed_of_strands {x : StrandId} (e : n.strands = m.strands) (h : CompletedIn n x) :
    CompletedIn m x := by
  unfold CompletedIn Machine.strand? at h ⊢
  rw [← e]
  exact h

end DeterminismSteps

open DeterminismSteps

theorem eventsStayWithTheirStrand : EventsStayWithTheirStrand := by
  intro C P _ c env m n src b step
  obtain ⟨es, he, made⟩ := (grown step).trace
  have eq : strandEvents n.trace b = strandEvents m.trace b ++ es.filter (·.source == .strand b) := by
    unfold strandEvents
    rw [he, List.filter_append]
  refine ⟨⟨_, eq.symm⟩, fun ne => ?_⟩
  rw [eq, List.filter_eq_nil_iff.mpr, List.append_nil]
  intro e mem same
  obtain ⟨hs, hb⟩ := made e mem
  have same := beq_iff_eq.mp same
  unfold Event.source at same
  cases src with
  | strand s =>
    rw [hb] at same
    simp only [ofHost, Bool.false_eq_true, ↓reduceIte] at same
    exact ne (by rw [← same, hs]; rfl)
  | _ =>
    rw [hb] at same
    simp only [ofHost, ↓reduceIte] at same
    split at same <;> cases same

theorem completedStays : CompletedStays := by
  intro C P _ c env m n src b step
  constructor
  · rintro ⟨st, found, done⟩
    cases src with
    | strand s =>
      by_cases e : b = s
      · subst e
        rw [stepAt_completed c env m (.strand b) ⟨st, found, done⟩] at step
        cases step
      · exact ⟨st, (grown step).others b e st found, done⟩
    | host s =>
      by_cases e : b = s
      · subst e
        simp only [stepAt] at step
        split at step
        · simp only [produceStep, found, done, Bool.not_true, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte] at step
          split at step <;> cases step
        · cases step
      · exact ⟨st, (grown step).others b e st found, done⟩
    | terminate =>
      simp only [stepAt] at step
      split at step
      · exact completed_of_strands (terminate_shape step).2.1.symm ⟨st, found, done⟩
      · cases step
  · intro ends h
    rcases endsOnlyByItsSource C P c env m n src step (open_before step) ends with rfl | ⟨s, _, _, rfl, _⟩
    · simp only [stepAt] at step
      split at step
      · exact completed_of_strands (terminate_shape step).2.1 h
      · cases step
    · exact completed_of_strands (ending_strand step ends).1 h

theorem ordersStayCovered : OrdersStayCovered := by
  intro C P _ c env m n src g step h
  have grew := grown step
  refine ⟨Nat.le_trans grew.shared h.1, Nat.le_trans grew.hostDone h.2.1,
    Nat.le_trans grew.ends h.2.2.1, fun o ob mem => ?_⟩
  obtain ⟨ob', found, le⟩ :=
    grew.objects o ob (Machine.obj?_of_mem (creationFresh C P c env.unordered m g.reached) mem)
  exact Nat.le_trans le (h.2.2.2 o ob' (Machine.mem_of_obj? found))

/-- Two steps that end the execution within the orders take the same place of
the order of host effects, which the host's termination takes or which names
one origin, and no two strands run in one. -/
theorem oneEndInTurn : OneEndInTurn := by
  intro C P _ c env m na nb a b g ha hb
  rcases ending_place ha with ⟨rfl, ta⟩ | ⟨s, st, f, rfl, hs, hf, os, ns⟩
  · rcases ending_place hb with ⟨rfl, _⟩ | ⟨_, _, _, _, _, _, _, nt⟩
    · rfl
    · rw [ta] at nt
      cases nt
  · rcases ending_place hb with ⟨rfl, tb⟩ | ⟨t, st', f', rfl, ht, hf', ot, _⟩
    · rw [tb] at ns
      cases ns
    · rw [os] at ot
      rw [StrandOrigins.originsApart g.reached hs ht hf hf' (Option.some.inj ot)]

end Kernel
