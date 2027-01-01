module

public import Whitefoot.DescribeProof.WaysKept.Words

/-! # Slots crossed before an access of the returning row -/

@[expose] public section

namespace Kernel.DescribeProof.Returns

/-- The position of a write is relative to this row, even when no
step of this strand followed its input in the execution. -/
def EarlierWrite (evs : List RowEvent) (i : Nat) (p : Place) : Prop :=
  ∃ k < i, ∃ a : Access, (RowEvent.accesses evs)[k]? = some a ∧ a.writes = true ∧ a.place = p

/-- Use the physical slots at the original head and capacity. Both
growth and shrinkage need a write before the observation at index i. -/
def CrossedSlots (sub : Subscript) (evs : List RowEvent) (i : Nat) (q : Place) (s now : Store) : Prop :=
  ∀ len head cap, descriptor now q = some (len, head, cap) →
    ∃ old, descriptor s q = some (old, head, cap) ∧ ∀ o, min len old ≤ o → o < max len old →
      ∃ p, EarlierWrite evs i p ∧ p.covers (q.below (Layout.slotPath (sub.slot head cap o))) = true

variable {sub : Subscript} {evs : List RowEvent} {i : Nat} {q : Place} {s mid now : Store}

theorem CrossedSlots.same (h : descriptor s q = descriptor now q) : CrossedSlots sub evs i q s now :=
  fun len _ _ desc => ⟨len, h.trans desc, fun _ lo hi => by omega⟩

/-- A reversal at the intermediate length still leaves each index
between the endpoints in at least one of the two intervals. -/
theorem CrossedSlots.trans (left : CrossedSlots sub evs i q s mid) (right : CrossedSlots sub evs i q mid now) :
    CrossedSlots sub evs i q s now := by
  intro len head cap desc
  obtain ⟨middle, atMid, later⟩ := right len head cap desc
  obtain ⟨old, atStart, earlier⟩ := left middle head cap atMid
  refine ⟨old, atStart, fun o lo hi => ?_⟩
  by_cases first : min middle old ≤ o ∧ o < max middle old
  · exact earlier o first.1 first.2
  exact later o (by omega) (by omega)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Recover the indexed end take from the write itself. The typing
witness belongs to the store immediately before that access. -/
theorem EarlierWrite.take (d : RowInput C P Ty) {n : Nat}
    (write : EarlierWrite d.events i (q.below [n])) (word : n ≠ Layout.slots)
    (typed : ∀ x : RowAccess d.toRowRun, (RowEvent.accesses x.prior).length < i →
      x.access.kind ≠ .read → x.access.place = q.below [n] →
      ∃ t, RowEdit.storageAt d.R.tc x.before (d.R.rootTy d.st.frames x.before) q = some t) :
    n = Layout.len ∧ ∃ pre op dest before prior, ∃ k : d.toRowRun.TakeAccesses pre op dest before prior,
      q = k.window ∧ k.start + 4 < i := by
  obtain ⟨j, earlier, a, at_, writes, place⟩ := write
  obtain ⟨x, idx⟩ := d.toRowRun.access_at j (List.getElem?_eq_some_iff.mp at_).1
  have listed := x.traceAccess
  rw [idx] at listed
  obtain rfl := Option.some.inj (at_.symm.trans listed)
  have nr : x.access.kind ≠ .read := by simpa [Access.writes] using writes
  obtain ⟨_, storage⟩ := typed x (by rw [idx]; exact earlier) nr place
  obtain ⟨len, pre, op, dest, before, prior, k, eq, pos⟩ := WaysKept.word_take d x nr storage word place
  exact ⟨len, pre, op, dest, before, prior, k, eq, by omega⟩

/-- The end take's consumption precedes its length write. The window
can wrap, so compute the slot with the take's own subscript. -/
theorem CrossedSlots.take {d : RowRun C P Ty} {pre : List (Ev Ty)} {op : RPlace Ty}
    {dest : String} {prior : List RowEvent} (k : d.TakeAccesses pre op dest s prior)
    (before : k.start + 4 < i) {len head cap : Nat}
    (input : descriptor s k.window = some (len + 1, head, cap))
    (output : descriptor now k.window = some (len, head, cap)) :
    CrossedSlots (d.R.tc.subscript k.windowTy) d.events i k.window s now := by
  obtain ⟨last, selected, mem⟩ := k.slot
  have step := (formation_ok selected).1
  rw [ov_step_some] at step
  simp only [selStep, input, Option.map_some, Option.some.injEq] at step
  rw [← step] at mem
  have slot : k.take.access.place =
      k.window.below (Layout.slotPath ((d.R.tc.subscript k.windowTy).slot head cap len)) := by
    simpa [Sel.places, slotPlaces, partOffsets] using mem
  intro n h c desc
  obtain ⟨en, rest⟩ := Prod.mk.inj (Option.some.inj (desc.symm.trans output))
  obtain ⟨eh, ec⟩ := Prod.mk.inj rest
  subst n h c
  refine ⟨_, input, fun o lo hi => ?_⟩
  have eq : o = len := by omega
  rw [eq, ← slot]
  refine ⟨_, ⟨_, ?_, k.take.access, k.take.traceAccess, ?_, rfl⟩, ov_covers_refl _⟩
  · rw [k.takeIndex]
    omega
  · rw [Access.writes, k.takeKind]
    rfl

end Kernel.DescribeProof.Returns
