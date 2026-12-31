module

public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.ConcurrencyProof.ReplayEdits
public import Whitefoot.OwnProofs.EntryKeySets

/-!
# The target of a borrow at a binding (#2182)

A binding writes the reference after evaluating its expression. Chapter 7
checks the selection in the store before the write: the place exists, and a
whole root holds an owned value. For an atom held during
a part move this can be a different store from the one left by the walk of
the acts. Removing a value can lose places, but cannot create one. Keep
this implication through the three changes of store in #2124.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

/-- Where a reference can be formed in the row's store it can be formed in
the arrival. An empty slot can still be an address. -/
def PlacesRemain (row arrival : Store) : Prop :=
  ∀ p, row.borrowedThere p = true → arrival.borrowedThere p = true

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

/-- A root that holds an owned value after one was taken held one before. -/
private theorem root_held (put : s.put p none = some s') {r : Root} (held : s'.ownsValue ⟨r, []⟩ = true) :
    s.ownsValue ⟨r, []⟩ = true := by
  by_cases at_ : r = p.root
  · subst at_
    obtain ⟨root, path⟩ := p
    cases path with
    | nil =>
      have gone : s'.get? ⟨root, []⟩ = none := StateProof.get?_put_self put
      have held : s'.ownsValue ⟨root, []⟩ = true := held
      simp [Store.ownsValue, gone] at held
    | cons i rest =>
      obtain ⟨v, _, _, here, _, _⟩ := FrameStep.put_cons (p := ⟨root, i :: rest⟩) rfl put
      have here : s.get? ⟨root, []⟩ = some (.owned v) := here
      show s.ownsValue ⟨root, []⟩ = true
      simp [Store.ownsValue, here]
  · obtain ⟨_, eq, _⟩ := FrameStep.put_root put
    have same : s'.root? r = s.root? r := by
      rw [eq]
      exact Store.root?_setRoot_other _ _ at_
    exact (PlaceFrame.owns_of_root same).symm.trans held

/-- One place taken in two stores leaves the same roots with an owned value,
where both had one. -/
private theorem root_left (one : s.put p none = some s') (two : t.put p none = some t') {r : Root}
    (left : s'.ownsValue ⟨r, []⟩ = true) (held : t.ownsValue ⟨r, []⟩ = true) : t'.ownsValue ⟨r, []⟩ = true := by
  by_cases at_ : r = p.root
  · subst at_
    obtain ⟨root, path⟩ := p
    cases path with
    | nil =>
      have gone : s'.get? ⟨root, []⟩ = none := StateProof.get?_put_self one
      have left : s'.ownsValue ⟨root, []⟩ = true := left
      simp [Store.ownsValue, gone] at left
    | cons i rest =>
      obtain ⟨_, v, _, _, _, eq⟩ := FrameStep.put_cons (p := ⟨root, i :: rest⟩) rfl two
      have here : t'.get? ⟨root, []⟩ = some (.owned v) := by
        rw [eq]
        exact Store.root?_setRoot_self _ _ _
      show t'.ownsValue ⟨root, []⟩ = true
      simp [Store.ownsValue, here]
  · obtain ⟨_, eq, _⟩ := FrameStep.put_root two
    have same : t'.root? r = t.root? r := by
      rw [eq]
      exact Store.root?_setRoot_other _ _ at_
    exact (PlaceFrame.owns_of_root same).trans held

theorem take (h : PlacesRemain s t) (put : s.put p none = some s') : PlacesRemain s' t := by
  intro q here
  obtain ⟨there, held⟩ := Bool.and_eq_true_iff.mp here
  exact h q (Bool.and_eq_true_iff.mpr
    ⟨(PlaceFrame.put_exists_of_not_above put (not_above put there)).symm.trans there, root_held put held⟩)

theorem takeBoth (h : PlacesRemain s t) (one : s.put p none = some s') (two : t.put p none = some t') :
    PlacesRemain s' t' := by
  intro q here
  obtain ⟨there, held⟩ := Bool.and_eq_true_iff.mp here
  obtain ⟨before, whole⟩ := Bool.and_eq_true_iff.mp (h.take one q here)
  exact Bool.and_eq_true_iff.mpr
    ⟨(PlaceFrame.put_exists_of_not_above two (not_above one there)).trans before, root_left one two held whole⟩

/-- Only what the root of a place holds, and whether the root exists, decide
whether a reference can be formed to the place. -/
private theorem borrowed_of_root (h : s.root? p.root = t.root? p.root)
    (e : s.rootExists p.root = t.rootExists p.root) : s.borrowedThere p = t.borrowedThere p := by
  unfold Store.borrowedThere
  rw [ReplayEdits.placeExists_of_root h e, PlaceFrame.owns_of_root h]

theorem close (h : PlacesRemain s t) (acts : s.acts = t.acts) (r : Root) (v : Option Held) :
    PlacesRemain (s.setRoot r v) (t.setRoot r v) := by
  intro q here
  by_cases at_ : q.root = r
  · refine (borrowed_of_root ?_ ?_).symm.trans here
    · rw [at_, Store.root?_setRoot_self, Store.root?_setRoot_self]
    · rw [FrameStep.rootExists_setRoot, FrameStep.rootExists_setRoot]
      cases q.root <;> simp only [Store.rootExists, acts]
  · have unchanged (u : Store) : (u.setRoot r v).borrowedThere q = u.borrowedThere q :=
      borrowed_of_root (Store.root?_setRoot_other u v at_) (FrameStep.rootExists_setRoot ..)
    rw [unchanged] at here ⊢
    exact h q here

end PlacesRemain

/-- The binding record for the result of this walk, at the access that
writes it. A cut of the row through the binding suffices. -/
inductive BoundBorrow (s : Store) (p : Place) (keys : List Place) : Prop where
  | atWrite {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowContext C P Ty)
      (last : EndShaped d.toInput) (x : RowAccess d.toRowRun) (name : String)
      (before : x.before = s) (bound : name ∈ d.node.evs.flatMap Ev.boundRefs)
      (record : .refBind (.binding d.f.act name) [p] (Held.ref p keys).support ∈ x.added)

theorem BoundBorrow.present {s : Store} {p : Place} {keys : List Place} (h : BoundBorrow s p keys) :
    s.borrowedThere p = true := by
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
