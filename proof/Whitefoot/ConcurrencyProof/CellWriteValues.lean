module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.StateProof.Basics

/-! # The value installed at a particular instruction [EXEC-3, PAR-4]

An ordinary write records the access but omits the value. A claim can
record a write access without changing the store. Keep the instruction,
its prefix and its continuation until the source has classified the write.
-/

@[expose] public section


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
  | @claim _ _ _ _ _ old value _ ha _ get update put =>
    cases value with
    | none => exact .inl (Option.some.inj put).symm
    | some v =>
      exact .inr ⟨some v, ⟨old, v, get, update, rfl⟩, put, by rw [ha]; rfl, nofun⟩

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

/-- A row starts the step's trace, with the marks its step puts on its
accesses. In particular two identical accesses cannot use the same
occurrence, and reference bindings count as records. -/
def Logged (events : List RowEvent) (trace : List Event) : Prop :=
  ∃ (w : WindowStamp) (tail : List EvKind), trace.map (·.kind) = events.map w.kind ++ tail

theorem Logged.atIndex {trace : List Event} (log : Logged events trace)
    {i : Nat} {v : Option Held} (seen : events[i]? = some (.access a v)) :
    ∃ e b, trace[i]? = some e ∧ e.kind = .access b ∧ b.kind = a.kind ∧ b.place = a.place := by
  obtain ⟨w, tail, eq⟩ := log
  have lt : i < (events.map w.kind).length := by
    rw [List.length_map]
    exact (List.getElem?_eq_some_iff.mp seen).1
  have at_ : (trace.map (·.kind))[i]? = some (.access (w.access a)) := by
    rw [eq, List.getElem?_append_left lt, List.getElem?_map, seen]
    rfl
  rw [List.getElem?_map] at at_
  obtain ⟨e, found, kind⟩ := Option.map_eq_some_iff.mp at_
  exact ⟨e, _, found, kind, rfl, rfl⟩

theorem At.logged {trace : List Event} (log : Logged events trace)
    {i : Nat} {p : Place} {w : Option Held} (edit : At r start initial final events ctl i p w) :
    ∃ e a, trace[i]? = some e ∧ e.kind = .access a ∧ a.place = p ∧ a.writes = true ∧
      (w = none → a.kind = .consume) := by
  obtain ⟨a, _, seen, place, write, clear⟩ := edit.record
  obtain ⟨e, b, found, kind, same, at_⟩ := log.atIndex seen
  refine ⟨e, b, found, kind, at_.trans place, ?_, fun none_ => same.trans (clear none_)⟩
  unfold Access.writes at write ⊢
  rw [same]
  exact write

/-- Forget the index only when projecting to the copy edit relation. -/
theorem typedEdits (run : execRow r start initial [] = .ok final events ctl)
    (q : Place) (T : Owned → Prop) (trace : List Event) (log : Logged events trace)
    (typed : ∀ i w, At r start initial final events ctl i q w → ∃ v, w = some (.owned v) ∧ T v) :
    Edits (fun p w => FrameStep.WrittenAt trace p w ∧ (p = q → ∃ v, w = some (.owned v) ∧ T v))
      q.root initial final := by
  apply (edits run q.root).mono
  rintro p w ⟨i, at_⟩
  obtain ⟨e, a, found, kind, place, write, clear⟩ := at_.logged log
  exact ⟨⟨e, List.mem_of_getElem? found, a, kind, write, place, clear⟩, fun eq => typed i w (eq ▸ at_)⟩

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
