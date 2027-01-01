module

public import Whitefoot.DescribeProof.WaysKept.Heads
public import Whitefoot.OwnProofs.EntryOccupancy
public import Whitefoot.OwnProofs.RowEdits
public import Whitefoot.OwnProofs.RowFormedStep

/-!
# What a row leaves of the words of a window (#2136)

A word of a window's descriptor tells where its slots lie [WIN-1]. A row writes
no such word by itself but the length, which an end take lowers. So a row that
writes or consumes no place at or above a window leaves the window's start and
capacity (`row_word`), whichever parts of it the row writes. A place at or
above a window is above each of its slots, so a row after which a reference into
the window is still valid has written no such place [REF-2].
-/

@[expose] public section


namespace Kernel
namespace WaysKept

open RowKept (startTy)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The row writes or consumes a place at or above `p`. -/
def Replaced (d : RowInput C P Ty) (p : Place) : Prop :=
  ∃ x : RowAccess d.toRowRun, x.access.kind ≠ .read ∧ x.access.place.covers p = true

/-- A write of a row at or below a word of a storage is at its length. -/
theorem word_length (d : RowInput C P Ty) (x : RowAccess d.toRowRun) (nr : x.access.kind ≠ .read)
    {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc x.before (d.R.rootTy d.st.frames x.before) p = some T)
    (word : i ≠ Layout.slots) (place : (p.below [i]).covers x.access.place = true) : i = Layout.len := by
  have untyped : ∀ {z : Place} {t : Ty},
      RowEdit.addressTy d.R.tc x.before (d.R.rootTy d.st.frames x.before) z = some t →
        (p.below [i]).covers z = true → False := fun typed over =>
    Bool.false_ne_true ((RowEditAccess.word_apart storage word typed).symm.trans over)
  have below : x.access.place.path ≠ [] := by
    intro none_
    have pre := (ov_covers_iff.mp place).2
    rw [none_] at pre
    simp [Place.below] at pre
  rcases RowEditAccess.access_place x nr (Access.off_below below) with
    ⟨_, _, ⟨t, typed⟩ | ⟨y, whole, _⟩⟩ | ⟨pre, op, dest, post, sa, events, atEvent, nonread, written⟩
  · exact (untyped typed place).elim
  · exact (below (by rw [whole]; rfl)).elim
  · obtain ⟨s, prior, boundary⟩ := d.toRowRun.boundary_exists pre ⟨_, events.symm⟩
    obtain ⟨k⟩ := d.toRowRun.take_accesses pre op dest post events s prior boundary
    rcases k.accesses x sa atEvent nonread written with take | shorten
    · obtain ⟨before, access⟩ := RowPop.matching_access (take.trans k.takeIndex.symm)
      obtain ⟨_, _, _, _, typed⟩ := k.takeOperand (op.extend [.part k.windowTy .last]) rfl
      obtain ⟨t, _, typed⟩ := RowEditClass.typed_address typed
        (by rw [k.takeKind]; decide) (by intro write; rw [k.takeKind] at write; cases write)
      rw [← before, ← access] at typed
      exact (untyped typed place).elim
    · obtain ⟨before, access⟩ := RowPop.matching_access (shorten.trans k.shortenIndex.symm)
      obtain ⟨t, window⟩ := RowPop.shorten_storage k
      rw [← before] at window
      rw [(congrArg Access.place access).trans k.shortenPlace] at place
      obtain ⟨root, pre⟩ := ov_covers_iff.mp place
      rcases List.prefix_concat_iff.mp (show p.path ++ [i] <+: k.window.path ++ [Layout.len] from pre) with same | inside
      · exact (List.cons.inj (List.append_inj' same rfl).2).1
      · exact (untyped (RowEdit.storage_facts window).1 (ov_covers_iff.mpr ⟨root, inside⟩)).elim

/-- What a row has left of the word `i` of the storage at `p`, as far as it has
replaced nothing at or above the storage. -/
structure WordKept (d : RowInput C P Ty) (p : Place) (i : Nat) (s : Store) : Prop where
  roots : d.node.beginsAtomic = false → d.R.rootTy d.st.frames s = startTy d
  storage : RowEdit.storageAt d.R.tc s (startTy d) p = RowEdit.storageAt d.R.tc d.m.store (startTy d) p
  word : s.get? (p.below [i]) = d.m.store.get? (p.below [i])

/-- An access that writes at or below the word is none a row makes before it has
replaced the storage: no part of a storage is a typed place, and a row writes no
word by itself but the length. -/
private theorem kept_off (d : RowInput C P Ty) {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc d.m.store (startTy d) p = some T) (word : i ≠ Layout.slots)
    (notLen : i ≠ Layout.len) (x : RowAccess d.toRowRun) (read : x.access.kind ≠ .read)
    (kept : WordKept d p i x.before) : (p.below [i]).covers x.access.place = false := by
  refine Bool.eq_false_iff.mpr fun place => ?_
  cases begins : d.node.beginsAtomic with
  | true =>
    obtain ⟨e, mem, isBegin⟩ := List.any_eq_true.mp begins
    cases e with
    | atomicBegin n h guard =>
      obtain ⟨_, _, whole, _⟩ := (RowShares.begin_write d (d.toRowRun.atomic_only mem) x read).1
      have pre := (ov_covers_iff.mp place).2
      rw [whole] at pre
      simp [Place.below, Place.binding] at pre
    | _ => simp at isBegin
  | false =>
    refine notLen (word_length (T := T) d x read ?_ word place)
    rw [kept.roots begins, kept.storage]
    exact storage

private theorem kept_access (d : RowInput C P Ty) {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc d.m.store (startTy d) p = some T) (word : i ≠ Layout.slots)
    (notLen : i ≠ Layout.len) (x : RowAccess d.toRowRun) (before : Replaced d p ∨ WordKept d p i x.before) :
    Replaced d p ∨ WordKept d p i x.after := by
  rcases before with done | kept
  · exact .inl done
  by_cases read : x.access.kind = .read
  · rw [x.advance.read_store read]
    exact .inr kept
  by_cases over : x.access.place.covers p = true
  · exact .inl ⟨x, read, over⟩
  obtain ⟨_, edit, _⟩ := RowKept.nonread_edit x.advance read
  have inside := kept_off d storage word notLen x read kept
  have off : x.access.place.overlaps (p.below [i]) = false := by
    refine Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr fun cover => ?_, inside⟩
    rcases cover_one cover with above | same
    · exact over above
    · rw [same, ov_covers_refl] at inside
      cases inside
  refine .inr ?_
  rcases edit with eq | ⟨w, put⟩
  · rw [← eq]
    exact kept
  · exact ⟨fun noBegin => (RowShares.access_types d noBegin x).trans (kept.roots noBegin),
      (RowEdit.storageAt_put put fun c => absurd c over).trans kept.storage, (StateProof.get?_put_apart put off).trans kept.word⟩

private theorem kept_entry (d : RowInput C P Ty) (p : Place) (i : Nat) : WordKept d p i d.m.store :=
  ⟨fun _ => rfl, rfl, rfl⟩

/-- At each event boundary of a row the word `i` of a storage, neither its slots
nor its length, is what it was, or the row has replaced the storage. -/
theorem boundary_word (d : RowInput C P Ty) {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc d.m.store (startTy d) p = some T) (word : i ≠ Layout.slots)
    (notLen : i ≠ Layout.len) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) :
    Replaced d p ∨ s.get? (p.below [i]) = d.m.store.get? (p.below [i]) :=
  (d.toRowRun.boundary_invariant (Q := fun u => Replaced d p ∨ WordKept d p i u) (.inr (kept_entry d p i))
    (kept_access d storage word notLen) cut).imp_right (·.word)

/-- A row that writes at the word or below it has replaced the storage. -/
theorem written_word (d : RowInput C P Ty) {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc d.m.store (startTy d) p = some T) (word : i ≠ Layout.slots)
    (notLen : i ≠ Layout.len) (x : RowAccess d.toRowRun) (read : x.access.kind ≠ .read)
    (place : (p.below [i]).covers x.access.place = true) : Replaced d p :=
  (d.toRowRun.prefix_invariant (Q := fun u => Replaced d p ∨ WordKept d p i u) (.inr (kept_entry d p i))
    (kept_access d storage word notLen) _ (Nat.le_of_lt (RowFormedStep.access_index d.toRowRun x)) x.path rfl).elim id
    fun kept => (Bool.false_ne_true ((kept_off d storage word notLen x read kept).symm.trans place)).elim

/-- When a row that begins no atomic statement ends, a storage it has not
replaced has the type it had. -/
theorem row_storage (d : RowDone C P Ty) {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc d.m.store (startTy d.toRowContext.toInput) p = some T) (word : i ≠ Layout.slots)
    (notLen : i ≠ Layout.len) (quiet : d.node.beginsAtomic = false) :
    Replaced d.toRowContext.toInput p ∨ RowEdit.storageAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) p = some T :=
  (d.toRowRun.boundary_invariant (Q := fun u => Replaced d.toRowContext.toInput p ∨ WordKept d.toRowContext.toInput p i u)
    (.inr (kept_entry d.toRowContext.toInput p i)) (kept_access d.toRowContext.toInput storage word notLen) d.finalBoundary).imp_right
    fun kept => by
      rw [kept.roots quiet, kept.storage]
      exact storage

/-- A row leaves the start and the capacity of a window as they were, unless it
writes or consumes a place at or above the window. -/
theorem row_word (d : RowDone C P Ty) {p : Place} {T : Ty} {i : Nat}
    (storage : RowEdit.storageAt d.R.tc d.m.store (startTy d.toRowContext.toInput) p = some T) (word : i ≠ Layout.slots)
    (notLen : i ≠ Layout.len) :
    Replaced d.toRowContext.toInput p ∨ d.store.get? (p.below [i]) = d.m.store.get? (p.below [i]) :=
  boundary_word d.toRowContext.toInput storage word notLen d.finalBoundary

end WaysKept
end Kernel
