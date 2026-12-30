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

end WriteOccurrences
