import Whitefoot.ConcurrencyProof.ReleasePrefix
import Whitefoot.CallProof.MemberTrace

/-! # Identify a step access by the event's position [EXEC-3] -/

namespace Kernel.CallProof

variable {P : Type}

private def recordedAccess (e : Event) : Option (StrandId × Access) :=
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

#print axioms AtTurn.indexed_cause
#print axioms AtTurn.made_indexed
#print axioms destination_at

end Kernel.CallProof
