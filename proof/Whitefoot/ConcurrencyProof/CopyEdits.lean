module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.MemberLineage.Origins
public import Whitefoot.StateProof.Writes.Contents

/-! # What a step preserves at a member's copy [WAIT-2]

The event for a write identifies its place but does not contain its value.
A successful write below a root can install only owned contents or a hole.
At the root itself the writer must also establish the form of the value.
-/

@[expose] public section


namespace Kernel.JoinCopies
open FrameStep

variable {s t : Store} {q : Place} {S : Place → Option Held → Prop}

/-- Includes an untouched key in a family that other keys changed. -/
theorem unchanged (edits : Edits S q.root s t)
    (apart : ∀ p w, S p w → p.overlaps q = false) : t.get? q = s.get? q := by
  apply Classical.byContradiction
  intro different
  obtain ⟨p, w, here, hit⟩ := edits.changes rfl different
  cases (apart p w here).symm.trans hit

theorem staysOwned (edits : Edits S q.root s t)
    (initial : ∃ v, s.get? q = some (.owned v))
    (writes : ∀ p w, S p w → p.overlaps q = true →
      p = q ∧ w ≠ none ∧ (q.path = [] → ∃ v, w = some (.owned v))) :
    ∃ v, t.get? q = some (.owned v) := by
  induction edits with
  | refl => exact initial
  | same _ eq ih =>
    rw [get?_of_root (q := q) eq]
    exact ih
  | @put a b p w _ here _ put ih =>
    cases hit : p.overlaps q with
    | false => rwa [get?_put_apart put hit]
    | true =>
      obtain ⟨rfl, filled, root⟩ := writes p w here hit
      rw [StateProof.get?_put_self put]
      by_cases whole : p.path = []
      · exact root whole
      have eq := StateProof.Writes.put_owned put whole
      cases h : ownedOf w with
      | none => exact (filled (by rw [eq, h]; rfl)).elim
      | some v => exact ⟨v, by rw [eq, h]; rfl⟩

variable {P : Type} {m n : Machine P} {actor y : StrandId} {x : CellPart}

theorem copyEdits (rel : FrameStep.Rel actor m n) (first : (y, 0) ∈ m.store.acts)
    (last : (y, 0) ∈ n.store.acts) :
    Edits (FrameStep.WrittenAt (stepEvents m n)) (x.copy (y, 0)).root m.store n.store := by
  apply rel.edits
  intro a name eq
  change Root.binding (y, 0) (copyName x.index) = .binding a name at eq
  cases eq
  exact ⟨first, last⟩

/-- Use the same preservation argument while the member runs and after
its return while its starter is still waiting for this group. -/
theorem protectedCopy (rel : FrameStep.Rel actor m n) (safe : Lineage.Protected m n y)
    (first : (y, 0) ∈ m.store.acts) (part : CellPart) :
    n.store.get? (part.copy (y, 0)) = m.store.get? (part.copy (y, 0)) := by
  obtain ⟨live, quiet⟩ := safe (y, 0) (Lineage.self y)
  apply unchanged (copyEdits rel first (live.mp first))
  rintro _ _ ⟨e, he, acc, kind, _, rfl, _⟩
  have off := quiet e he acc kind (copyName part.index)
  have diff : acc.place.root ≠ (part.copy (y, 0)).root := by
    intro eq
    change acc.place.root = .binding (y, 0) (copyName part.index) at eq
    simp [Place.overlaps, Place.covers, Place.binding, eq] at off
  simp [Place.overlaps, Place.covers, diff, Ne.symm diff]

/-- Project the write classification onto a non-root copy. No assumption
about the value in a write event is needed for an indexed part. -/
theorem indexedCopy (rel : FrameStep.Rel actor m n) (first : (y, 0) ∈ m.store.acts)
    (last : (y, 0) ∈ n.store.acts) (sub : x.sub ≠ [])
    (initial : ∃ v, m.store.get? (x.copy (y, 0)) = some (.owned v))
    (writes : ∀ e ∈ stepEvents m n, ∀ a, e.kind = .access a → a.writes = true →
      a.place.overlaps (x.copy (y, 0)) = true →
      a.place = x.copy (y, 0) ∧ a.kind ≠ .consume) :
    ∃ v, n.store.get? (x.copy (y, 0)) = some (.owned v) := by
  apply staysOwned (copyEdits rel first last) initial
  rintro _ w ⟨e, he, a, kind, write, rfl, consume⟩ hit
  obtain ⟨eq, keep⟩ := writes e he a kind write hit
  exact ⟨eq, fun h => keep (consume h), fun h => (sub h).elim⟩

end Kernel.JoinCopies
