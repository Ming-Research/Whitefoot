module

public import Whitefoot.ConcurrencyProof.LateSteps
public import Whitefoot.ConcurrencyProof.StepOrders

/-!
# The ordered events of a rearranged step (#1870)

A rearranged step has a label alike the one it had. So its ordered effects are
the same events (`EventsAlike.ordered`), and a step after which the execution
goes on makes no event that ends it (`runningEvents`). The accesses a host
event lists are events of its step (`listed`), so two steps whose accesses are
apart make no two host events that conflict.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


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
      | (cases ok; exfalso; revert h; simp [no]; done)
      | (cases ok; intro bad; unfold Machine.emit at bad; split at bad <;> cases bad)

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

/-! ## The accesses a host event lists -/

/-- An event lists no access beyond `accs`. -/
def Lists (accs : List Access) (k : EvKind) : Prop := ∀ a ∈ k.hostAccesses, a ∈ accs

/-- Without a host effect no event lists an access. -/
theorem unlisted {y : StrandId} {es : List Effect} {accs : List Access} (t : Tally y m n es)
    (no : Effect.host ∉ es) : ReplaySides.Adds (Lists accs) m n := by
  obtain ⟨new, tr, eq, _⟩ := t.events
  refine ⟨new, tr, fun e he a ha => ?_⟩
  have none : Effect.host ∉ effectsOf e.kind := fun h => no (eq ▸ List.mem_flatMap.mpr ⟨e, he, h⟩)
  cases k : e.kind <;> simp [EvKind.hostAccesses, effectsOf, k] at ha none

/-- A host call is no boundary of an application. -/
theorem rowStamp_host (m : Machine P) (store : Store) (st : Strand P) (f : Frame P) (fs : List (Frame P))
    (fn : HostFn) (args : List Owned) (waits : Bool) (dest : Place) (writes : List Place) (next : P) :
    rowStamp c m store st f fs (.host fn args waits dest writes next) = ⟨none, [], none⟩ := rfl

/-- Only a host call's event lists the accesses of its row. -/
theorem controlLists {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs lists : List Access} {eff es : List Effect} (hr : m.record = true)
    (ok : applyControl env m st f callers ctl accs eff = .next n es) (no : Effect.host ∉ eff)
    (host : ∀ fn args waits dest writes next, ctl = .host fn args waits dest writes next → lists = accs) :
    ReplaySides.Adds (Lists lists) m n := by
  by_cases h : Effect.host ∈ es
  · have quiet : ∀ {ks : List EvKind}, (∀ k ∈ ks, k.hostAccesses = []) → ∀ k ∈ ks, Lists lists k := by
      intro ks all k hk a ha
      rw [all k hk] at ha
      cases ha
    cases ctl
    case host fn args waits dest writes next =>
      obtain rfl := host fn args waits dest writes next rfl
      simp only [applyControl] at ok
      split at ok
      · split at ok
        · cases ok
        · cases ok
          exact ((((ReplaySides.Adds.refl m).counts _ _).emit (quiet (by simp [EvKind.hostAccesses]))).set _)
      · split at ok
        · cases ok
        · rename_i hw
          split at ok
          · rename_i hd
            cases ok
            refine ReplaySides.Adds.set (((((ReplaySides.Adds.refl m).counts _ _).emit ?_)).trans
              (unlisted (y := st.id) (((Tally.refl _).writes hw).write hd) (by simp))) _
            intro k hk a ha
            obtain rfl := List.mem_singleton.mp hk
            exact ha
          · cases ok
    all_goals
      simp only [applyControl] at ok
      repeat' split at ok
      all_goals first
        | (cases ok; done)
        | (cases ok; exact absurd h no)
        | (cases ok; exfalso; revert h; simp [no]; done)
        | (cases ok
           exact ((ReplaySides.Adds.refl m).finish _).emit (quiet (by simp [EvKind.hostAccesses])))
        | (cases ok
           exact (((ReplaySides.Adds.refl m).finish _).emit (quiet (by simp [EvKind.hostAccesses]))).counts _ _)
  · obtain ⟨more, eq, t⟩ := controls hr ok
    exact unlisted t fun mem => h (eq ▸ List.mem_append_right _ mem)

theorem owedHost {st : Strand P} {p : Pending} {es : List Effect} (ok : pendingStep m st p = .next n es) :
    Effect.host ∉ es := by
  cases p <;> simp only [pendingStep] at ok <;> (repeat' split at ok) <;>
    first
      | (cases ok; done)
      | (cases ok; simp; done)
      | (cases ok; split <;> simp)

/-- The accesses a host event of a step lists are events of the step. -/
theorem listed (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (no : src ≠ .terminate) : ∀ e ∈ stepEvents m n, ∀ a ∈ e.kind.hostAccesses,
      ∃ e' ∈ stepEvents m n, e'.kind = .access a := by
  have hr := (FrameStep.inv_reaches reach (FrameStep.inv_start c)).record
  have none : ReplaySides.Adds (Lists []) m n → ∀ e ∈ stepEvents m n, ∀ a ∈ e.kind.hostAccesses,
      ∃ e' ∈ stepEvents m n, e'.kind = .access a := by
    rintro ⟨new, tr, each⟩ e he a ha
    rw [stepEvents_append tr] at he
    exact absurd (each e he a ha) (by simp)
  cases src with
  | terminate => exact absurd rfl no
  | host s =>
    simp only [stepAt] at step
    split at step
    · refine none ?_
      unfold produceStep at step
      split at step <;> try contradiction
      split at step <;> try contradiction
      split at step <;> try contradiction
      dsimp only at step
      split at step <;> try contradiction
      rename_i b made
      unfold produce at made
      generalize hpairs : writePairs _ _ _ _ = result at made
      cases result with
      | error => contradiction
      | ok u =>
        change (Except.ok (u.markHost m.trace.size) : Except String (Machine P)) = .ok b at made
        cases made
        cases step
        have before : ReplaySides.Adds (Lists []) m u :=
          ((ReplaySides.Adds.refl m).emit (by simp [Lists, EvKind.hostAccesses])).trans
            (unlisted (y := s) ((Tally.refl _).writes hpairs) (by simp))
        obtain ⟨new, tr, each⟩ := before
        refine ReplaySides.Adds.same (n := u.markHost m.trace.size)
          ⟨_, Machine.markHost_append tr, ?_⟩ rfl
        intro e he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
        exact each e' he'
    · cases step
  | strand s =>
    simp only [stepAt] at step
    obtain ⟨b, es, raw⟩ := stepBy_next step
    obtain rfl := ReplaySteps.commitOf step raw
    have t := strandTally hr raw
    obtain ⟨going, ⟨x, look, active⟩, room⟩ := stepStrand_next_shape raw
    cases hp : x.pending with
    | cons p rest =>
      rw [stepStrand_pending going look active room hp] at raw
      exact none ((unlisted t (owedHost raw)).same rfl)
    | nil =>
      cases hm : x.mode with
      | run =>
        rw [stepStrand_row going look active room hp hm] at raw
        obtain ⟨f, fs, store, evs, ctl, frames, row, control⟩ := ChildEvents.rowSplit raw
        by_cases call : ∃ fn args waits dest writes next, ctl = .host fn args waits dest writes next
        case neg =>
          rw [Machine.afterStampedRow_eq] at control
          have start := rowTally hr store x.id evs (rowStamp c m store { x with steps := x.steps + 1 } f fs ctl)
          have rest := controlLists (lists := []) (start.record.trans hr) control (by simp)
            fun _ _ _ _ _ _ is => absurd ⟨_, _, _, _, _, _, is⟩ call
          exact none (((unlisted start (by simp)).trans rest).same rfl)
        obtain ⟨fn, args, waits, dest, writes, next, rfl⟩ := call
        rw [rowStamp_host] at control
        have start : Tally x.id m (m.afterRow x.id store evs)
            (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) := by
          have made := rowTally hr store x.id evs (WindowStamp.mk Option.none [] Option.none)
          rw [WindowStamp.kinds_none] at made
          exact made
        have rec' : (m.afterRow x.id store evs).record = true := start.record.trans hr
        obtain ⟨new, tr, each⟩ := controlLists (m := m.afterRow x.id store evs) rec' control (by simp)
          fun _ _ _ _ _ _ _ => rfl
        obtain ⟨first, tr', eq⟩ : ∃ first, (m.afterRow x.id store evs).trace.toList = m.trace.toList ++ first ∧
            ∀ a ∈ RowEvent.accesses evs, ∃ e' ∈ first, e'.kind = .access a := by
          refine ⟨FrameStep.emitted ({ m with store := store } : Machine P) x.id (evs.map RowEvent.toEvKind), ?_, ?_⟩
          · unfold Machine.afterRow
            obtain ⟨os, e⟩ := FrameReads.noteClaims_objects (RowEvent.accesses evs)
              (({ m with store := store } : Machine P).emit x.id (evs.map RowEvent.toEvKind))
            rw [e]
            show (({ m with store := store } : Machine P).emit x.id (evs.map RowEvent.toEvKind)).trace.toList = _
            rw [FrameStep.emit_eq _ _ _ (by exact hr)]
            exact FrameStep.trace_toList_append _ _
          · intro a ha
            obtain ⟨re, hre, eq⟩ := List.mem_filterMap.mp ha
            cases re with
            | refBind _ _ _ => cases eq
            | access a' v =>
              cases eq
              exact ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hre, rfl⟩, rfl⟩, rfl⟩
        have whole : (commit b es).trace.toList = m.trace.toList ++ (first ++ new) := by
          rw [← List.append_assoc, ← tr']
          exact tr
        rw [stepEvents_append whole]
        intro e he a ha
        rcases List.mem_append.mp he with old | made
        · exfalso
          have quiet : ReplaySides.Adds (Lists []) m (m.afterRow x.id store evs) :=
            unlisted start (by simp)
          obtain ⟨first', tr'', each'⟩ := quiet
          obtain rfl := List.append_cancel_left (tr'.symm.trans tr'')
          exact absurd (each' e old a ha) (by simp)
        · obtain ⟨e', he', k⟩ := eq a (each e made a ha)
          exact ⟨e', List.mem_append_left _ he', k⟩
      | joining ids cells next =>
        simp only [stepStrand, going, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
        repeat' split at raw
        all_goals first
          | (cases raw; done)
          | (cases raw; exact none ((unlisted t (by simp)).same rfl))
      | atomic o h seen next =>
        have free : Effect.host ∉ es := by
          simp only [stepStrand, going, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte,
            atomicStep] at raw
          repeat' split at raw
          all_goals first
            | (cases raw; done)
            | (cases raw; simp)
        exact none ((unlisted t free).same rfl)
      | host k dest writes next produced =>
        simp only [stepStrand, going, look, active, room, hp, hm, Bool.false_eq_true, ↓reduceIte] at raw
        split at raw
        · cases raw
        · split at raw
          · rename_i hw
            cases raw
            refine none (ReplaySides.Adds.same (((ReplaySides.Adds.refl m).emit ?_).trans
              (unlisted (y := s) ((Tally.refl _).write hw) (by simp))) rfl)
            simp [Lists, EvKind.hostAccesses]
          · cases raw

/-! ## Alike lists of events -/

theorem ordered_clear (x : Effect) (e : Event) : ordered x e.clear = ordered x e := by
  obtain ⟨_, k, _, _⟩ := e
  cases x <;> cases k <;> rfl

theorem ordered_window (x : Effect) {e : Event} (h : e.kind.records = true) : ordered x e = false := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> first | (cases x <;> rfl) | cases h

theorem ordered_scope (x : Effect) {e : Event} {rs : List Root} (h : e.kind = .scopeEnd rs) : ordered x e = false := by
  cases x <;> simp [ordered, Event.shared, Event.host, h]

/-- The ordered effects of one kind among events, without the holders a
window record defers a loss for. -/
def orderedIn (x : Effect) (l : List Event) : List Event := (l.filter (ordered x)).map Event.clear

theorem orderedIn_append (x : Effect) (l l' : List Event) :
    orderedIn x (l ++ l') = orderedIn x l ++ orderedIn x l' := by
  unfold orderedIn
  rw [List.filter_append, List.map_append]

theorem orderedIn_length (x : Effect) (l : List Event) : (orderedIn x l).length = l.countP (ordered x) := by
  rw [orderedIn, List.length_map, List.countP_eq_length_filter]

theorem orderedIn_origins (x : Effect) (l : List Event) :
    (orderedIn x l).map (·.origin) = (l.filter (ordered x)).map (·.origin) := by
  rw [orderedIn, List.map_map]
  rfl

theorem mem_orderedIn {x : Effect} {l : List Event} {e : Event} (h : e ∈ orderedIn x l) :
    ∃ e' ∈ l, ordered x e' = true ∧ e'.clear = e := by
  obtain ⟨e', mem, eq⟩ := List.mem_map.mp h
  exact ⟨e', (List.mem_filter.mp mem).1, (List.mem_filter.mp mem).2, eq⟩

theorem orderedIn_exact {x : Effect} (h : ∀ e, ordered x e = true → e.clear = e) (l : List Event) :
    orderedIn x l = l.filter (ordered x) := by
  refine (List.map_congr_left fun e mem => ?_).trans (List.map_id _)
  exact h e (List.mem_filter.mp mem).2

theorem clear_of_host {e : Event} (h : e.host = true) : e.clear = e := by
  obtain ⟨_, k, _, _⟩ := e
  cases k <;> first | rfl | cases h

theorem orderedIn_host (l : List Event) : orderedIn .host l = l.filter Event.host :=
  orderedIn_exact (x := .host) (fun _ => clear_of_host) l

theorem clear_of_handleEnd {e : Event} {o : ObjId} (h : e.kind = .handleEnd o) : e.clear = e := by
  obtain ⟨_, k, _, _⟩ := e
  cases h
  rfl

/-- Alike lists of events hold the same ordered effects. -/
theorem _root_.Kernel.EventsAlike.ordered {l l' : List Event} (h : EventsAlike l l') (x : Effect) :
    orderedIn x l = orderedIn x l' := by
  unfold orderedIn
  induction h using EventsAlike.induct with
  | empty => rfl
  | left some_ ih => rw [List.filter_cons_of_neg (by simp [ordered_window x some_]), ih]
  | right some_ ih => rw [List.filter_cons_of_neg (by simp [ordered_window x some_]), ih]
  | @both e e' l l' _ _ _ shape _ ih =>
    rcases Event.alike_of_shape shape with same | ⟨rs, rs', k, k', _⟩
    · have count : StepCounts.ordered x e' = StepCounts.ordered x e := by
        rw [← ordered_clear x e, ← ordered_clear x e', same]
      cases he : StepCounts.ordered x e with
      | false => rw [List.filter_cons_of_neg (by simp [he]), List.filter_cons_of_neg (by simp [count, he]), ih]
      | true =>
        rw [List.filter_cons_of_pos he, List.filter_cons_of_pos (count.trans he), List.map_cons, List.map_cons, ih, same]
    · rw [List.filter_cons_of_neg (by simp [ordered_scope x k]), List.filter_cons_of_neg (by simp [ordered_scope x k']),
        ih]

end ReorderEvents
end Kernel
