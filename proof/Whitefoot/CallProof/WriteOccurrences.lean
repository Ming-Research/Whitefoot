module

public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.ConcurrencyProof.ReleasePrefix
public import Whitefoot.CallProof.MemberTrace

/-! # Identify a step access by the event's position [EXEC-3] -/

@[expose] public section


namespace Kernel.CallProof

variable {P : Type}

def recordedAccess (e : Event) : Option (StrandId × Access) :=
  match e.kind with
  | .access a => some (e.strand, a)
  | _ => none

/-- Count only earlier accesses in this turn. Equal events at different
indices remain distinct even if other events occur between them. -/
def accessOrdinal (m n : Machine P) (i : Nat) : Nat :=
  (((stepEvents m n).take (i - m.trace.size)).filterMap recordedAccess).length

variable {ms : Nat → Machine P} {t i : Nat} {e : Event} {a : Access}

theorem AtTurn.indexed (turn : AtTurn ms t i e) (kind : e.kind = .access a) :
    (stepAccesses (ms t) (ms (t+1)))[accessOrdinal (ms t) (ms (t+1)) i]? =
      some (e.strand, a) := by
  let events := stepEvents (ms t) (ms (t+1))
  let j := i - (ms t).trace.size
  have seen : events[j]? = some e := by
    unfold events j stepEvents
    rw [List.getElem?_drop, Nat.add_sub_of_le turn.fresh, Array.getElem?_toList]
    exact turn.seen
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp seen
  have parts : events = events.take j ++ e :: events.drop (j+1) := by
    rw [← eq, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  have hit : recordedAccess e = some (e.strand, a) := by simp [recordedAccess, kind]
  change (events.filterMap recordedAccess)[((events.take j).filterMap recordedAccess).length]? = _
  have splitEvents := congrArg (List.filterMap recordedAccess) parts
  rw [List.filterMap_append, List.filterMap_cons, hit] at splitEvents
  rw [splitEvents, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Strand and actor are constant across the step. Only the indexed
lookup above supplies the ordinal used for row and control causes. -/
theorem AtTurn.made_indexed {C : Type} [Code C P] {c : C} {env : Env} {p : Nat}
    (turn : AtTurn ms t i e) (run : RunTo c env ms p) (lt : t < p) (kind : e.kind = .access a) :
    ∃ x st, MadeAt ms t (accessOrdinal (ms t) (ms (t+1)) i) e.strand x a ∧
      (ms t).strand? e.strand = some st ∧ st.origin = e.origin := by
  obtain ⟨_, x, st, made, look, origin⟩ := turn.made run lt kind
  exact ⟨x, st, ⟨turn.indexed kind, made.actor⟩, look, origin⟩

/-- The release lookup uses the trace index, while the cause uses the
filtered ordinal. Keep both on the very step supplying the actor. -/
theorem AtTurn.indexed_cause {C : Type} [Code C P] {c : C} {env : Env} {p : Nat}
    (turn : AtTurn ms t i e) (run : RunTo c env ms p) (lt : t < p) (kind : e.kind = .access a) :
    (ms (t+1)).objectReleaseAt i = (ms p).objectReleaseAt i ∧
    ∃ st x, (ms t).strand? e.strand = some st ∧ st.actor = some x ∧ st.origin = e.origin ∧
      MadeAt ms t (accessOrdinal (ms t) (ms (t+1)) i) e.strand x a ∧
      Cause c (ms t) st (accessOrdinal (ms t) (ms (t+1)) i) a := by
  obtain ⟨x, st, made, lookup, origin⟩ := turn.made_indexed run lt kind
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨_, _, actual, seen, why⟩ := cause (run.started (Nat.le_of_lt lt)) step made.listed
  obtain ⟨other, otherAt, actor⟩ := made.actor
  cases Option.some.inj (lookup.symm.trans otherAt)
  cases Option.some.inj (lookup.symm.trans seen)
  exact ⟨ChildEvents.releaseAt_reaches (run.started lt) (run.reaches lt (Nat.le_refl _))
    (Array.getElem?_eq_some_iff.mp turn.seen).1, st, x, lookup, actor, origin, made, why⟩

theorem destination_at {ds : List Place} {vs : List Held} {st : Strand P}
    {d : Place} {v : Held} (hit : ((ds.map st.reached).zip vs)[i]? = some (d, v)) :
    ∃ q, ds[i]? = some q ∧ vs[i]? = some v ∧ st.reached q = d := by
  obtain ⟨target, value⟩ := List.getElem?_zip_eq_some.mp hit
  rw [List.getElem?_map] at target
  obtain ⟨q, at_, eq⟩ := Option.map_eq_some_iff.mp target
  exact ⟨q, at_, value, eq⟩

def pairAccess (pair : Place × Held) : Access :=
  { kind := .write, place := pair.1 }

private theorem written_accesses (s : StrandId) (p : Place) (v : Held) :
    (EvKind.ofWrite { kind := .write, place := p } p v).filterMap access? =
      [{ kind := .write, place := p }] := by
  unfold EvKind.ofWrite RowEvent.ofWrite
  split <;> rfl

/-- Reference binding records following a write do not use a result slot. -/
private theorem pairs_list {m n : Machine P} {s : StrandId} {hs : List ObjId}
    {ps : List (Place × Held)} (record : m.record = true)
    (ok : writePairs m s hs ps = .ok n) :
    ∃ ks, StepUses.Lists m n ks ∧ ks.filterMap access? = ps.map pairAccess := by
  induction ps generalizing m with
  | nil =>
    rw [writePairs] at ok
    cases ok
    exact ⟨[], ⟨[], by simp, rfl⟩, rfl⟩
  | cons pr rest ih =>
    obtain ⟨p, v⟩ := pr
    rw [writePairs] at ok
    split at ok
    · rename_i u written
      unfold lifecycleWrite at written
      dsimp only at written
      split at written
      · rename_i store _ _
        cases written
        obtain ⟨ks, more, accesses⟩ := ih (by rw [Machine.emit_record]; exact record) ok
        have first : StepUses.Lists m (({ m with store } : Machine P).emit s
            (EvKind.ofWrite { kind := .write, place := p } p v))
            (EvKind.ofWrite { kind := .write, place := p } p v) := by
          exact StepUses.Lists.emit ({ m with store } : Machine P) s _ record
        refine ⟨_, first.trans more, ?_⟩
        rw [List.filterMap_append, accesses, written_accesses]
        rfl
      · cases written
    · cases ok

private theorem return_list {u n : Machine P} {env : Env} {st : Strand P}
    {f g : Frame P} {gs : List (Frame P)} {vs : List Owned}
    {accs : List Access} {eff es : List Effect} (record : u.record = true)
    (step : applyControl env u st f (g :: gs) (.ret vs) accs eff = .next n es) :
    ∃ ks, StepUses.Lists u n ks ∧ ks.filterMap access? =
      ((f.dests.map st.reached).zip (vs.map Held.owned)).map pairAccess := by
  have first : StepUses.Lists u ((u.emit st.id (activationEnd u f.act)).dropActivation f.act)
      (activationEnd u f.act) := (StepUses.Lists.emit u st.id _ record).same rfl
  have recs : ((u.emit st.id (activationEnd u f.act)).dropActivation f.act).record = true :=
    (Machine.emit_record u st.id (activationEnd u f.act)).trans record
  have silent : (activationEnd u f.act).filterMap access? = [] := by
    unfold activationEnd
    split <;> rfl
  simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at step
  have full : (if (!f.dests.isEmpty) = true then
      (f.dests.map st.reached).zip (vs.map Held.owned) else []) =
      (f.dests.map st.reached).zip (vs.map Held.owned) := by
    cases f.dests <;> rfl
  rw [full] at step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · cases step
  split at step
  · rename_i written
    cases step
    obtain ⟨ks, more, events⟩ := pairs_list recs written
    refine ⟨_, (first.trans more).same rfl, ?_⟩
    rw [List.filterMap_append, silent, List.nil_append, events]
  · cases step

/-- Subtract exactly the returning row's accesses. The remaining index
selects both the saved destination and the result supplied to it. -/
theorem return_destination_at {m u n : Machine P} {env : Env} {st : Strand P}
    {f g : Frame P} {gs : List (Frame P)} {vs : List Owned} {row : List RowEvent}
    {eff es : List Effect} {k : Nat} {s : StrandId}
    {stamp : WindowStamp} (prefixEvents : StepUses.Lists m u (stamp.kinds row))
    (record : u.record = true)
    (step : applyControl env u st f (g :: gs) (.ret vs) (RowEvent.accesses row) eff = .next n es)
    (after : (RowEvent.accesses row).length ≤ k)
    (hit : (stepAccesses m n)[k]? = some (s, a)) :
    ∃ q v, f.dests[k - (RowEvent.accesses row).length]? = some q ∧
      vs[k - (RowEvent.accesses row).length]? = some v ∧
      a = { kind := .write, place := st.reached q } := by
  obtain ⟨ks, more, events⟩ := return_list record step
  obtain ⟨trace, tr, kinds⟩ := prefixEvents.trans more
  have at_ := (access_at tr hit).1
  have past : ((RowEvent.accesses row).map stamp.access).length ≤ k := by
    rw [List.length_map]
    exact after
  have splitEvents : accessesOf trace = (trace.map Event.kind).filterMap access? := by
    rw [List.filterMap_map]
    rfl
  rw [splitEvents, kinds, List.filterMap_append, accesses_row, events,
    List.getElem?_append_right past, List.length_map, List.getElem?_map] at at_
  obtain ⟨⟨d, w⟩, pair, eq⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨q, dest, val, reach⟩ := destination_at pair
  rw [List.getElem?_map] at val
  obtain ⟨v, value, _⟩ := Option.map_eq_some_iff.mp val
  exact ⟨q, v, dest, value, by rw [reach]; exact eq.symm⟩

#print axioms return_destination_at
#print axioms AtTurn.indexed_cause
#print axioms AtTurn.made_indexed
#print axioms destination_at

end Kernel.CallProof
