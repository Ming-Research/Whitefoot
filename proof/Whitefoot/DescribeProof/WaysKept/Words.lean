import Whitefoot.DescribeProof.WaysKept.Heads
import Whitefoot.OwnProofs.EntryOccupancy
import Whitefoot.OwnProofs.RowEdits

/-!
# What a row leaves of the words of a window (#2136)

A word of a window's descriptor tells where its slots lie [WIN-1]. A row writes
no such word by itself but the length, which an end take lowers. So a row that
writes or consumes no place at or above a window leaves the window's start and
capacity (`row_word`), whichever parts of it the row writes. A place at or
above a window is above each of its slots, so a row after which a reference into
the window is still valid has written no such place [REF-2].
-/

namespace Kernel
namespace WaysKept

open RowKept (startTy)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The row writes or consumes a place at or above `p`. -/
def Replaced (d : RowContext C P Ty) (p : Place) : Prop :=
  ∃ x : RowAccess d.toRowRun, x.access.kind ≠ .read ∧ x.access.place.covers p = true

/-- A write of a row at a word of a storage is at its length. -/
theorem word_length (d : RowContext C P Ty) (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read)
    {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc x.before (d.R.rootTy d.st.frames x.before) p = some T)
    (word : i ≠ Layout.slots) (place : x.access.place = p.below [i]) : i = Layout.len := by
  have untyped : ∀ {t : Ty},
      RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) x.access.place = some t → False := by
    intro t typed
    have apart := RowEditAccess.word_apart storage word typed
    rw [place, ov_covers_refl] at apart
    cases apart
  rcases RowEditAccess.access_place x nr with
    ⟨_, _, ⟨t, typed⟩ | ⟨y, whole, _⟩⟩ | ⟨pre, op, dest, post, sa, events, atEvent, nonread, written⟩
  · exact (untyped typed).elim
  · have path := congrArg Place.path (place.symm.trans whole)
    simp [Place.below, Place.binding] at path
  · obtain ⟨s, prior, boundary⟩ := d.toRowRun.boundary_exists pre ⟨_, events.symm⟩
    obtain ⟨k⟩ := d.toRowRun.take_accesses pre op dest post events s prior boundary
    rcases k.accesses x sa atEvent nonread written with take | shorten
    · obtain ⟨before, access⟩ := RowPop.matching_access (take.trans k.takeIndex.symm)
      obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (op.extend [.part k.windowTy .last]) rfl
      obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
        (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
      rw [← before, ← access] at typed
      exact (untyped typed).elim
    · obtain ⟨_, access⟩ := RowPop.matching_access (shorten.trans k.shortenIndex.symm)
      have eq : p.below [i] = k.window.below [Layout.len] :=
        place.symm.trans ((congrArg Access.place access).trans k.shortenPlace)
      exact (below_one_inj eq).2

/-- What a row has left of the word `i` of the storage at `p`, as far as it has
replaced nothing at or above the storage. -/
private structure WordKept (d : RowContext C P Ty) (p : Place) (i : Nat) (s : Store) : Prop where
  roots : d.node.beginsAtomic = false → d.R.rootTy d.st.frames s = startTy d
  storage : RowEdit.storageAt d.R.tc s (startTy d) p = RowEdit.storageAt d.R.tc d.m.store (startTy d) p
  word : RowKept.SameHead (d.m.store.get? (p.below [i])) (s.get? (p.below [i]))

/-- At each event boundary of a row the word `i` of a storage, neither its slots
nor its length, is what it was, or the row has replaced the storage. -/
theorem boundary_word (d : RowContext C P Ty) {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc d.m.store (startTy d) p = some T) (word : i ≠ Layout.slots)
    (notLen : i ≠ Layout.len) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) :
    Replaced d p ∨ RowKept.SameHead (d.m.store.get? (p.below [i])) (s.get? (p.below [i])) := by
  suffices Replaced d p ∨ WordKept d p i s from this.imp_right (·.word)
  refine d.toRowRun.boundary_invariant (Q := fun u => Replaced d p ∨ WordKept d p i u)
    (.inr ⟨fun _ => rfl, rfl, .same _⟩) (fun x before => ?_) cut
  rcases before with done | ⟨roots, same, head⟩
  · exact .inl done
  by_cases read : x.access.kind = .read
  · rw [x.advance.read_store read]
    exact .inr ⟨roots, same, head⟩
  by_cases over : x.access.place.covers p = true
  · exact .inl ⟨x, read, over⟩
  obtain ⟨_, edit, _⟩ := RowKept.nonread_edit x.advance read
  have off : x.access.place.covers (p.below [i]) ≠ true := by
    intro cover
    rcases cover_one cover with above | place
    · exact over above
    cases begins : d.node.beginsAtomic with
    | true =>
      obtain ⟨e, mem, isBegin⟩ := List.any_eq_true.mp begins
      cases e with
      | atomicBegin n h guard =>
        have whole := (RowShares.begin_write d (d.toRowRun.atomic_only mem) x read).1
        have path := congrArg Place.path (place.symm.trans whole)
        simp [Place.below, Place.binding] at path
      | _ => simp at isBegin
    | false =>
      refine notLen (word_length (T := T) d x read ?_ word place)
      rw [roots begins, same]
      exact storage
  refine .inr ⟨fun noBegin => (RowShares.access_types d noBegin x).trans (roots noBegin), ?_,
    head.trans (edit.head off)⟩
  rcases edit with eq | ⟨w, put⟩
  · rw [← eq]
    exact same
  · rw [RowEdit.storageAt_put put (fun c => absurd c over)]
    exact same

/-- A row leaves the start and the capacity of a window as they were, unless it
writes or consumes a place at or above the window. -/
theorem row_word (d : RowDone C P Ty) {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc d.m.store (startTy d.toRowContext) p = some T) (word : i ≠ Layout.slots)
    (notLen : i ≠ Layout.len) :
    Replaced d.toRowContext p ∨ RowKept.SameHead (d.m.store.get? (p.below [i])) (d.store.get? (p.below [i])) :=
  boundary_word d.toRowContext storage word notLen d.finalBoundary

end WaysKept
end Kernel
