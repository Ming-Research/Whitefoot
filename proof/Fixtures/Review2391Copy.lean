import Fixtures.Review2391Values

namespace Review2391.Copy
open CellWriteValues Kernel Kernel.SourceCopyValues Kernel.CellWriteValues
def z : StrandId := [1]
def q := marked.copy (z, 0)
def redirect : List (CellPlaces × Place) := [(other, copyPlace (z,0) 1),
    (target, q), (target, copyPlace ([],0) 0)]
def actor : Strand SourcePt := {id := z, frames := [], redirect}
def a : Access := {kind := .write, place := q}
def event : Event := {strand := z, origin := z, kind := .access a}
def m : Machine SourcePt :=
  {store := {acts := [(z,0)], roots := [(q.root, value 7)]}, strands := [actor]}
def n : Machine SourcePt := {m with trace := #[event, event]}
def bad := m.store.setRoot q.root (some byte)
def steps : Row Nat := .write target byte markTail

example : target.redirectBy redirect = q := rfl
example : execRow actor.reach steps m.store [] =
    .ok n.store [.access a none, .access a none] (.goto 0) := rfl
theorem first : At actor.reach steps m.store n.store [.access a none, .access a none]
    (.goto 0) 0 q (some byte) :=
  ⟨steps, m.store, [], a, [.access a none], markTail, bad, .entry, rfl,
    .write rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, nofun⟩

theorem invalid : ¬ LegalAt marked z bad := by
  rintro ⟨_, absent | ⟨v, h, ht⟩⟩
  · cases absent
  · change some byte = some (.owned v) at h
    cases h
    change Varied.CellTy.Values (.int 64 false) (.int 8 false 7) at ht
    cases ht

theorem ok : LegalAt marked z m.store :=
  ⟨True.intro, .inr ⟨.int 64 false 7, rfl, HasType.int 64 false 7 (by decide)⟩⟩

theorem projected : ActiveEdits marked z m n := by
  have ev : ∀ e ∈ stepEvents m n, e = event := by
    intro e h
    change e ∈ [event, event] at h
    simpa using h
  refine ⟨?_, ?_, .refl⟩
  · intro e h _ _ _ _
    rw [ev e h]
    exact List.prefix_refl _
  · intro e h acc k _
    rw [ev e h] at k
    change EvKind.access a = .access acc at k
    cases k
    intro st found p cl dest outside hit selected original covered
    change target = p at original
    cases original
    exact ⟨rfl, rfl⟩

theorem endLegal : LegalAt marked z n.store := by
  refine (advance (n := n) ok ?_ projected.edits).1
  intro e mem acc kind _ _
  change e ∈ [event, event] at mem
  have eq : e = event := by simpa using mem
  subst e
  change EvKind.access a = .access acc at kind
  cases kind
  exact ⟨rfl, nofun⟩
-- The indexed conclusion of transfer cannot hide the first put.
example : ¬ (∀ i w, At actor.reach steps m.store n.store [.access a none, .access a none]
    (.goto 0) i q w → ∃ e b v, (stepEvents m n)[i]? = some e ∧ e.kind = .access b ∧
      b.place = q ∧ b.writes = true ∧ w = some (.owned v) ∧ Varied.sourceDomain marked v) := by
  intro each
  obtain ⟨_, _, _, _, _, _, _, eq, ht⟩ := each _ _ first
  cases eq
  change Varied.CellTy.Values (.int 64 false) (.int 8 false 7) at ht
  cases ht

end Review2391.Copy
