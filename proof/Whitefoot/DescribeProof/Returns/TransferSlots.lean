module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.DescribeProof.WaysKept.Words
public import Whitefoot.OwnProofs.RowWrites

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

private theorem pop_length {d : RowRun C P Ty} {pre post : List (Ev Ty)} {op : RPlace Ty}
    {dest : String} {prior : List RowEvent} (k : d.TakeAccesses pre op dest s prior)
    (events : d.node.evs = pre ++ .pop op dest :: post)
    (start : k.start = (d.captures pre).accesses +
      (resolveAccesses d.widths d.context (d.captures pre).input op).length)
    (atLen : k.len.access.place = k.window.below [Layout.len]) :
    k.shorten.after.get? (k.window.below [Layout.len]) =
      heldPred (s.get? (k.window.below [Layout.len])) := by
  have writes := (d.event_writes events).2
  have quiet := RowOwners.noWrites_resolve (kw := d.widths) d.context (d.captures pre).input op
  simp only [evWrites, evAccesses, List.length_append, List.length_cons, List.length_nil] at writes
  rw [RowWrites.held_skip quiet, ← start] at writes
  have left : (Written.value (heldPred (foundAt d.snapshot (RowEvent.accesses d.events) k.start)) : Written Ty).leaves
      d.R.tc (leftAt d.snapshot (RowEvent.accesses d.events) (k.start + 4)) = true := by
    have stop : (d.captures pre).accesses +
        ((resolveAccesses d.widths d.context (d.captures pre).input op).length + 6) - 6 = k.start := by omega
    rw [stop] at writes
    exact (Bool.and_eq_true_iff.mp writes).1
  have found := k.len.found
  rw [k.lenIndex, k.lenStore, atLen] at found
  have after := k.shorten.left
  rw [k.shortenIndex, k.shortenPlace] at after
  rw [found, after] at left
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp left).2

private theorem pop_descriptor {d : RowRun C P Ty} {pre : List (Ev Ty)} {op : RPlace Ty}
    {dest : String} {prior : List RowEvent} (k : d.TakeAccesses pre op dest s prior)
    (length : k.shorten.after.get? (k.window.below [Layout.len]) =
      heldPred (s.get? (k.window.below [Layout.len]))) :
    ∃ len head cap, descriptor s k.window = some (len + 1, head, cap) ∧
      descriptor k.shorten.after k.window = some (len, head, cap) := by
  obtain ⟨last, selected, mem⟩ := k.slot
  obtain ⟨j, slot⟩ := last_slot selected mem
  have adjacent : k.shorten.before = k.take.after := by
    have after := k.take.snapshot_after
    rw [k.takeIndex] at after
    have before : d.snapshot (RowEvent.accesses k.shorten.prior).length = some k.shorten.before :=
      k.shorten.path.storeBefore
    rw [k.shortenIndex] at before
    exact Option.some.inj (before.symm.trans after)
  have words (n : Nat) (off : Layout.len ≠ n) (outside : Layout.slots ≠ n) :
      wordAt k.shorten.after k.window n = wordAt s k.window n := by
    unfold wordAt
    have same : k.shorten.after.get? (k.window.below [n]) = s.get? (k.window.below [n]) := by
      refine Eq.trans (b := k.shorten.before.get? (k.window.below [n])) ?_ ?_
      · rcases k.shorten.advance.storeEffect with ⟨eq, _⟩ | ⟨_, put, _⟩
        · rw [eq]
        rw [k.shortenPlace] at put
        exact FrameStep.get?_put_apart put (ov_below_apart k.window [] [] [] off)
      · rw [adjacent]
        refine Eq.trans (b := k.take.before.get? (k.window.below [n])) ?_ (by rw [k.takeStore])
        rcases k.take.advance.storeEffect with ⟨eq, _⟩ | ⟨_, put, _⟩
        · rw [eq]
        rw [slot] at put
        exact FrameStep.get?_put_apart put (ov_below_apart k.window [] [j] [] outside)
    rw [same]
  have step := (formation_ok selected).1
  rw [ov_step_some] at step
  cases h : descriptor s k.window with
  | none => simp [selStep, h] at step
  | some triple =>
    obtain ⟨n, head, cap⟩ := triple
    cases n with
    | zero =>
      simp only [selStep, h, Option.map_some, Option.some.injEq] at step
      rw [← step] at mem
      simp [Sel.places, partOffsets, slotPlaces] at mem
    | succ n =>
      refine ⟨n, head, cap, rfl, ?_⟩
      have old := (ov_desc_words h).1
      have new : wordAt k.shorten.after k.window Layout.len = some n := by
        unfold wordAt at old ⊢
        rw [length]
        split at old <;> try contradiction
        rename_i bits sign v hv
        rw [hv]
        change some (v - 1).toNat = some n
        have hv' := Option.some.inj old
        congr 1
        omega
      unfold descriptor at h ⊢
      rw [old] at h
      rw [new, words Layout.head (by decide) (by decide), words Layout.cap (by decide) (by decide)]
      cases hh : wordAt s k.window Layout.head <;> cases hc : wordAt s k.window Layout.cap <;>
        rw [hh, hc] at h <;> cases h <;> rfl

/-- Recover the indexed end take from the write itself. The typing
witness belongs to the store immediately before that access. -/
theorem EarlierWrite.take (d : RowInput C P Ty) {n : Nat}
    (write : EarlierWrite d.events i (q.below [n])) (word : n ≠ Layout.slots)
    (typed : ∀ x : RowAccess d.toRowRun, (RowEvent.accesses x.prior).length < i →
      x.access.kind ≠ .read → x.access.place = q.below [n] →
      ∃ t, RowEdit.storageAt d.R.tc x.before (d.R.rootTy d.st.frames x.before) q = some t) :
    n = Layout.len ∧ ∃ pre op dest before prior, ∃ k : d.toRowRun.TakeAccesses pre op dest before prior,
      q = k.window ∧ k.start + 4 < i ∧
      CrossedSlots (d.R.tc.subscript k.windowTy) d.events i k.window before k.shorten.after := by
  obtain ⟨j, earlier, a, at_, writes, place⟩ := write
  obtain ⟨x, idx⟩ := d.toRowRun.access_at j (List.getElem?_eq_some_iff.mp at_).1
  have listed := x.traceAccess
  rw [idx] at listed
  obtain rfl := Option.some.inj (at_.symm.trans listed)
  have nr : x.access.kind ≠ .read := by simpa [Access.writes] using writes
  obtain ⟨_, storage⟩ := typed x (by rw [idx]; exact earlier) nr place
  obtain ⟨len, pre, op, dest, before, prior, k, eq, pos, ⟨post, events⟩, start, atLen⟩ :=
    WaysKept.word_take d x nr storage word place
  have lt : k.start + 4 < i := by omega
  obtain ⟨_, _, _, input, output⟩ := pop_descriptor k (pop_length k events start atLen)
  exact ⟨len, pre, op, dest, before, prior, k, eq, lt, CrossedSlots.take k lt input output⟩

end Kernel.DescribeProof.Returns
