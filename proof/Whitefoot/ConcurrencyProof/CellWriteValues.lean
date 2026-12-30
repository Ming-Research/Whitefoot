import Whitefoot.ConcurrencyProof.FrameStep
import Whitefoot.OwnProofs.RowSteps
import Whitefoot.StateProof.Basics

/-! # The value installed at a particular instruction [EXEC-3, PAR-4]

An ordinary write records the access but omits the value. A claim can
record a write access without changing the store. Keep the instruction,
its prefix and its continuation until the source has classified the write.
-/

namespace Kernel.CellWriteValues

open FrameStep

variable {P : Type} {r : StrandReach} {start row next : Row P} {initial s t final : Store}
  {acc added events : List RowEvent} {a : Access} {ctl : Control P}

/-- The edit made by the instruction. A failed claim has no edit. -/
def Installs (row : Row P) (s : Store) (a : Access) (w : Option Held) : Prop :=
  match row with
  | .write _ v _ => w = some v
  | .consume .. => w = none
  | .claim _ update _ => ∃ old v, s.get? a.place = some old ∧ update old = some v ∧ w = some v
  | _ => False

theorem effect (move : RowAdvance r row s a added next t) :
    t = s ∨ ∃ w, Installs row s a w ∧ s.put a.place w = some t ∧
      a.writes = true ∧ (w = none → a.kind = .consume) := by
  cases move with
  | read => exact .inl rfl
  | consume ha _ _ put => exact .inr ⟨none, rfl, put, by rw [ha]; rfl, fun _ => by rw [ha]⟩
  | write ha _ put => exact .inr ⟨_, rfl, put, by rw [ha]; rfl, nofun⟩
  | claim ha _ get update put =>
    split at put
    · exact .inl (Option.some.inj put).symm
    · exact .inr ⟨_, ⟨_, _, get, update, rfl⟩, put, by rw [ha]; rfl, nofun⟩

/-- A particular edit in a successful execution. The index in the row's
records is the length of the prefix, including preceding reference bindings. -/
def At (r : StrandReach) (start : Row P) (initial final : Store) (events : List RowEvent)
    (ctl : Control P) (i : Nat) (p : Place) (w : Option Held) : Prop :=
  ∃ row s acc a added next t, RowPrefix r start initial row s acc ∧ acc.length = i ∧
    RowAdvance r row s a added next t ∧ execRow r next t (acc ++ added) = .ok final events ctl ∧
    a.place = p ∧ Installs row s a w ∧ s.put p w = some t ∧
    a.writes = true ∧ (w = none → a.kind = .consume)

theorem At.record {i : Nat} {p : Place} {w : Option Held}
    (at_ : At r start initial final events ctl i p w) :
    ∃ a v, events[i]? = some (.access a v) ∧ a.place = p ∧ a.writes = true ∧
      (w = none → a.kind = .consume) := by
  obtain ⟨_, _, acc, a, _, _, _, _, rfl, move, run, place, _, _, write, clear⟩ := at_
  obtain ⟨more, eq⟩ := own_execRow_extends _ _ _ _ _ _ _ run
  obtain ⟨v, rest, first⟩ := move.starts
  refine ⟨a, v, ?_, place, write, clear⟩
  rw [eq, first, List.append_assoc]
  simp

theorem edits (run : execRow r start initial [] = .ok final events ctl) (root : Root) :
    Edits (fun p w => ∃ i, At r start initial final events ctl i p w) root initial final := by
  refine execRow_induction r start initial final events ctl run
    (fun u _ => Edits (fun p w => ∃ i, At r start initial final events ctl i p w) root initial u) .refl ?_
  intro row' u before access es after v path move tail prior
  rcases effect move with rfl | ⟨w, installed, put, write, clear⟩
  · exact prior
  · exact prior.trans (Edits.of_put put
      ⟨before.length, row', u, before, access, es, after, v, path, rfl, move, tail,
        rfl, installed, put, write, clear⟩ root)

/-- Project the stronger, indexed evidence to the edit relation used for
a whole copy. The embedding can include events before and after this row. -/
theorem typedEdits (run : execRow r start initial [] = .ok final events ctl)
    (q : Place) (T : Owned → Prop) (trace : List Event)
    (embed : ∀ i a v, events[i]? = some (.access a v) → ∃ e ∈ trace, e.kind = .access a)
    (typed : ∀ i w, At r start initial final events ctl i q w → ∃ v, w = some (.owned v) ∧ T v) :
    Edits (fun p w => WrittenAt trace p w ∧ (p = q → ∃ v, w = some (.owned v) ∧ T v))
      q.root initial final := by
  apply (edits run q.root).mono
  rintro p w ⟨i, at_⟩
  obtain ⟨a, v, seen, place, write, clear⟩ := at_.record
  obtain ⟨e, mem, kind⟩ := embed i a v seen
  exact ⟨⟨e, mem, a, kind, write, place, clear⟩, fun eq => typed i w (eq ▸ at_)⟩

/-- At a path disjoint from the edits the initial contents survive, even
when another part of the same root has changed. Otherwise a typed write
supplies the contents. -/
theorem kept {S : Place → Option Held → Prop} {q : Place} {T : Owned → Prop}
    (changes : Edits S q.root s t)
    (writes : ∀ p w, S p w → p.overlaps q = true → p = q ∧ ∃ v, w = some (.owned v) ∧ T v) :
    t.get? q = s.get? q ∨ ∃ v, t.get? q = some (.owned v) ∧ T v := by
  induction changes with
  | refl => exact .inl rfl
  | same _ eq ih => rwa [get?_of_root (q := q) eq]
  | @put _ _ p w _ here _ put ih =>
    cases hit : p.overlaps q with
    | false => rwa [get?_put_apart put hit]
    | true =>
      obtain ⟨eq, val⟩ := writes p w here hit
      subst p
      rw [StateProof.get?_put_self put]
      exact .inr val

#print axioms typedEdits
#print axioms kept

end Kernel.CellWriteValues
