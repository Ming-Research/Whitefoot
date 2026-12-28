import Whitefoot.DescribeProof.Expressions.Values
import Whitefoot.ConcurrencyProof.MemberPlaceFrame
import Whitefoot.ConcurrencyProof.ReplayEdits
import Whitefoot.OwnProofs.EntryKeySets

/-!
# The target of a borrow at a binding (#2182)

A binding writes the reference after evaluating its expression. Chapter 7
checks the selection in the store before the write. For an atom held during
a part move this can be a different store from the one left by the walk of
the acts. Removing a value can lose places, but cannot create one. Keep
this implication through the three changes of store in #2124.
-/

namespace Kernel
namespace DescribeProof

/-- Every address in the row's store is also an address in the arrival.
An empty slot can still be an address. -/
def PlacesRemain (row arrival : Store) : Prop :=
  ∀ p, row.placeExists p = true → arrival.placeExists p = true

namespace PlacesRemain

variable {s t s' t' : Store} {p q : Place}

theorem refl (s : Store) : PlacesRemain s s := fun _ h => h

/-- An address left after taking a value cannot be strictly below it. -/
private theorem not_above (put : s.put p none = some s') (here : s'.placeExists q = true)
    (covers : p.covers q = true) : q.path.length ≤ p.path.length := by
  obtain ⟨root, tail, parts⟩ := ov_covers_iff.mp covers
  apply Nat.le_of_not_gt
  intro shorter
  have held := ((PlaceFrame.exists_iff s' q).mp here).2.1 p.path.length shorter
  rw [root, ← parts, List.take_left] at held
  simp only [Store.holds, StateProof.get?_put_self put, Option.isSome_none] at held
  cases held

theorem take (h : PlacesRemain s t) (put : s.put p none = some s') : PlacesRemain s' t := by
  intro q here
  exact h q ((PlaceFrame.put_exists_of_not_above put (not_above put here)).symm.trans here)

theorem takeBoth (h : PlacesRemain s t) (one : s.put p none = some s') (two : t.put p none = some t') :
    PlacesRemain s' t' := by
  intro q here
  rw [PlaceFrame.put_exists_of_not_above two (not_above one here)]
  exact h.take one q here

theorem close (h : PlacesRemain s t) (acts : s.acts = t.acts) (r : Root) (v : Option Held) :
    PlacesRemain (s.setRoot r v) (t.setRoot r v) := by
  intro q here
  by_cases at_ : q.root = r
  · refine (ReplayEdits.placeExists_of_root ?_ ?_).symm.trans here
    · rw [at_, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [FrameStep.rootExists_setRoot, FrameStep.rootExists_setRoot]
      cases q.root <;> simp only [Store.rootExists, acts]
  · have unchanged (u : Store) : (u.setRoot r v).placeExists q = u.placeExists q :=
      ReplayEdits.placeExists_of_root (Store.root?_setRoot_other u v at_) (FrameStep.rootExists_setRoot ..)
    rw [unchanged] at here ⊢
    exact h q here

end PlacesRemain

/-- The binding record for the result of this walk, at the access that
writes it. A cut of the row through the binding suffices. -/
inductive BoundBorrow (s : Store) (p : Place) (keys : List Place) : Prop where
  | atWrite {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
      (last : EndShaped d) (x : RowAccess d.toRowRun) (name : String)
      (before : x.before = s) (bound : name ∈ d.node.evs.flatMap Ev.boundRefs)
      (record : .refBind (.binding d.f.act name) [p] (Held.ref p keys).support ∈ x.added)

theorem BoundBorrow.present {s : Store} {p : Place} {keys : List Place} (h : BoundBorrow s p keys) :
    s.placeExists p = true := by
  cases h with
  | atWrite d last x name before bound record =>
    have all := (d.formedPlacesPresent last x name [p] _ (.ref p keys) bound record rfl rfl).1
    rw [before] at all
    exact List.all_eq_true.mp all p List.mem_cons_self

/-- The successful alternative of a held atom's paired walks. The reference
is the same. The stores can differ at the places already taken. -/
theorem bound_at_end {e : Tree} {s t : Store} {events : List RowEvent} {h : Held}
    (remain : PlacesRemain s t)
    (bound : borrowedOutright e ≠ none → ∀ p keys, h = .ref p keys → BoundBorrow s p keys) :
    BorrowAtEnd e (.gives t events h) := by
  intro borrow u es p keys eq
  cases eq
  exact remain p (bound borrow p keys rfl).present

/-- A binding at the end of an ordinary row walk uses one store. -/
theorem bound_in_row {R : Reader} {src : SourceProgram} {strand : Strand SourcePt}
    {f : Frame SourcePt} {rd : ActReads (R.setting src)} {fuel : Nat} {e : Tree} {s : Store}
    (bound : borrowedOutright e ≠ none → ∀ u events p keys, Walks (Q := SourcePt) strand.reach s
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel e) (.gives u events (.ref p keys)) →
        BoundBorrow u p keys) :
    FormsProof.RowBorrowPresent R src strand f rd fuel e s :=
  fun borrow u events p keys walk => (bound borrow u events p keys walk).present

end DescribeProof
end Kernel
