import Whitefoot.CallProof.WriteOccurrences
import Fixtures.MemberStores
import Whitefoot.CallProof.WriteTransport

/-! # Repeated events in a turn and repeated keys in a view [PAR-1] -/

namespace WriteOccurrences
open Kernel Kernel.CallProof

private def put : Event :=
  ⟨[], .access { kind := .write, place := .binding ([], 0) "p" }, [], false⟩

private def takeRoot : Event :=
  ⟨[], .access { kind := .consume, place := .binding ([], 0) "p" }, [], false⟩

-- Synthetic trace. The old event is outside the step. The free is
-- inside it but has no access ordinal.
private def history (m : Machine Nat) : Nat → Machine Nat
  | 0 => { m with trace := #[put] }
  | _ => { m with trace := #[put, takeRoot, put, ⟨[], .free 1, [], false⟩, put] }

example (m : Machine Nat) : accessOrdinal (history m 0) (history m 1) 2 = 1 := rfl
example (m : Machine Nat) : accessOrdinal (history m 0) (history m 1) 4 = 2 := rfl
example (m : Machine Nat) : accessOrdinal (history m 0) (history m 1) 4 ≠ 1 := by
  change 2 ≠ (1 : Nat)
  decide

example {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
    {p t i : Nat} {e : Event} {a : Access} (run : RunTo c env ms p) (lt : t < p)
    (turn : AtTurn ms t i e) (kind : e.kind = .access a) :
    ∃ x st, MadeAt ms t (accessOrdinal (ms t) (ms (t+1)) i) e.strand x a ∧
      (ms t).strand? e.strand = some st ∧ st.origin = e.origin :=
  turn.made_indexed run lt kind

private def cell : FootAccess Nat :=
  { use := .opWrite 0 "add" true true, place := some 0 }

private def sharedKey : SiteView Nat :=
  .loop { accesses := [{ use := .write, place := some 0 }, cell] }

example : Physical.Ordinary sharedKey 0 0 0 := fun _ _ _ _ _ => Nat.zero_le _

example {r : List (CellPlaces × Place)} {p x : Place} (copy : CopyRoot x.root) :
    ¬ Physical.Image r (Physical.Ordinary sharedKey 1 0 0) p x := by
  intro image
  cases image with
  | plain outside => exact outside copy
  | copy allowed _ _ _ _ _ =>
    exact Nat.not_succ_le_self 0 (allowed cell (by simp [sharedKey, SiteView.member]) rfl 0 rfl)

open ArgumentRuns.MemberStores (root)
open OwnFixture (cells empty full)

private def store (v : Owned) : Store :=
  { roots := [(root.root, .owned v)], acts := [([], 0)] }

private def slot (i : Nat) := root.below (Layout.slotPath 0 ++ Layout.slotPath i)

example : PositionTyped cells { acts := [([], 0)] } root (some "u64") (some "u64") :=
  ⟨rfl, _, _, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

example : PositionTyped cells (store (full [empty 1])) (slot 0)
    (some "Ring<Slots<u64>>") (some "u64") :=
  ⟨rfl, _, _, rfl, rfl, .inr ⟨_, rfl, _, rfl, .inl rfl⟩⟩

example : ¬ PositionTyped cells (store (empty 1)) (slot 0)
    (some "Ring<Slots<u64>>") (some "u64") :=
  fun h => Bool.false_ne_true h.1

-- The type walk alone does not test the last slot's bound.
example : typeAtPath cells "Ring<Slots<u64>>" (full [empty 1]) (slot 1).path = some "u64" := rfl

example : ¬ PositionTyped cells (store (full [empty 1])) (slot 1)
    (some "Ring<Slots<u64>>") (some "u64") :=
  fun h => Bool.false_ne_true h.1

example (s : Store) (q : Place) : ¬ PositionTyped cells s q none none := by
  rintro ⟨_, _, _, eq, _⟩
  cases eq

example (s : Store) (q : Place) (ty : String) : ¬ PositionTyped cells s q (some ty) none := by
  rintro ⟨_, _, _, _, eq, _⟩
  cases eq

-- A declared length has the type of a word only. The path alone gives
-- it no part type.
example : ConcretePath cells "Ring<Slots<u64>>" (full [empty 1]) [Layout.len] (some cells.word) :=
  ⟨_, rfl, .inr ⟨rfl, [], Layout.len, _, rfl, by decide, rfl, rfl, rfl⟩⟩

example : ¬ ConcretePath cells "Ring<Slots<u64>>" (full [empty 1]) [Layout.len] (some "bool") := by
  rintro ⟨_, same, how⟩
  cases same
  rcases how with part | ⟨word, _⟩
  · exact absurd part (by decide)
  · exact absurd word (by decide)

-- The held variant decides the type of the payload. The same position
-- of the other variant is a different part.
private def chosen (tag : Nat) : Owned := .agg false tag (.full (OwnFixture.u 1) .nil)

example : ConcretePath cells "TokenOrCell" (chosen 1) [0] (some "Cell") := ⟨_, rfl, .inl rfl⟩

example : ¬ ConcretePath cells "TokenOrCell" (chosen 0) [0] (some "Cell") := by
  rintro ⟨_, same, how⟩
  cases same
  rcases how with part | ⟨word, _⟩
  · exact absurd part (by decide)
  · exact absurd word (by decide)

/-- A listing that only defines the root covers no write to a held one. -/
example {P Q T : Type} {views : P → SiteView Q} {den : Machine P → Frame P → PlaceReading Q}
    {tc : TypeCells T} {typeOf : Q → Option T} {start now : Machine P} {g : Frame P}
    {k : MemberKey} {a : Access} {ty : T} {held : Held}
    (only : ∀ u ∈ ((views g.point).member k.index).accesses, u.own = false → u.use.writes = true →
      u.defines = true)
    (occupied : now.store.root? a.place.root = some held) :
    ¬ WriteAtLaunch views den tc typeOf start now g k a ty := by
  rintro ⟨u, mem, own, write, vacant, _⟩
  have none_ := vacant (only u mem own write)
  rw [occupied] at none_
  cases none_

-- An earlier edit of a sibling or a descendant is no covering write of
-- slot 0, while one of any strict ancestor is.
example : (slot 1).covers (slot 0) = false := by decide
example : ((slot 0).below [0]).covers (slot 0) = false := by decide
example : root.covers (slot 0) = true := by decide

-- An earlier strict ancestor is therefore selected before the slot.
example {ms : Nat → Machine SourcePt} {j t n u h v : Nat} {y z : StrandId}
    {x : ActId} {a b d : Access}
    (shortest : ∀ i h z x e, CoveringWrite ms j t n y a i h z x e →
      b.place.path.length ≤ e.place.path.length)
    (above : CoveringWrite ms j t n y a u h z x d) (less : d.place.path.length < v)
    (selected : b.place.path.length = v) : False := by
  have := shortest u h z x d above
  omega

-- The prefix for an earlier covering occurrence includes earlier
-- accesses in its own turn, even when the disputed turn is the same.
example {ms : Nat → Machine SourcePt} {j t h n : Nat} {y z : StrandId}
    {x : ActId} {a b : Access} (writers : CoverWriters ms j t n y a)
    (hit : CoveringWrite ms j t n y a t h z x b) :
    CoverWriters ms j t h y b :=
  writers.restrict hit

example {ms : Nat → Machine SourcePt} {j t h n : Nat} {y z : StrandId}
    {x : ActId} {a b : Access} (writers : CoverWriters ms j t n y a)
    (after : j < t) (before : h < n) (made : MadeAt ms t h z x b)
    (writes : b.writes = true) (covers : b.place.covers a.place = true) :
    ¬ FreshIn ms j t n y a :=
  fun fresh => writers.exclude fresh after (.inr ⟨rfl, before⟩) made writes covers

example {C P : Type} [Code C P] {c : C} {env : Env} {ms : Nat → Machine P}
    {p t i : Nat} {e : Event} {a : Access} (run : RunTo c env ms p) (lt : t < p)
    (turn : AtTurn ms t i e) (kind : e.kind = .access a)
    (program : (ms p).objectReleaseAt i = false) :
    (ms (t+1)).objectReleaseAt i = false ∧
    ∃ st x, (ms t).strand? e.strand = some st ∧ st.actor = some x ∧ st.origin = e.origin ∧
      Cause c (ms t) st (accessOrdinal (ms t) (ms (t+1)) i) a := by
  obtain ⟨flag, st, x, lookup, actor, origin, _, why⟩ := turn.indexed_cause run lt kind
  exact ⟨flag.trans program, st, x, lookup, actor, origin, why⟩

example {P : Type} (st : Strand P) (q : Place) (v w : Held) (ne : v ≠ w) :
    ∃ target, [q, q][1]? = some target ∧ [v, w][1]? = some w ∧
      st.reached target = st.reached q ∧ [v, w][0]? ≠ some w := by
  obtain ⟨target, pos, value, equal⟩ := destination_at
    (ds := [q, q]) (vs := [v, w]) (i := 1) (st := st) (d := st.reached q) (v := w) rfl
  exact ⟨target, pos, value, equal, fun h => ne (Option.some.inj h)⟩

-- Two equal destinations emit equal accesses. Only the result ordinal
-- distinguishes their values, even if the row already wrote this place.
example {P : Type} {m u n : Machine P} {env : Env} {st : Strand P}
    {f g : Frame P} {gs : List (Frame P)} {q : Place} {v w : Owned}
    {row : List RowEvent} {eff es : List Effect} {a : Access}
    {stamp : WindowStamp} (prefixEvents : StepUses.Lists m u (stamp.kinds row))
    (record : u.record = true) (dests : f.dests = [q, q])
    (step : applyControl env u st f (g :: gs) (.ret [v, w]) (RowEvent.accesses row) eff = .next n es)
    (hit : (stepAccesses m n)[(RowEvent.accesses row).length + 1]? = some (st.id, a)) :
    a = { kind := .write, place := st.reached q } ∧
      ((f.dests.map st.reached).zip [Held.owned v, Held.owned w])[1]? =
        some (a.place, Held.owned w) := by
  obtain ⟨p, r, target, value, access⟩ :=
    return_destination_at prefixEvents record step (Nat.le_succ _) hit
  simp [dests] at target value
  subst p r
  rw [access, dests]
  exact ⟨rfl, rfl⟩

end WriteOccurrences
