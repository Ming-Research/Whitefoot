module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.DescribeProof.WaysKept.Words
public import Whitefoot.OwnProofs.RowWrites
public import Whitefoot.OwnProofs.WordPlaces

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

theorem same_word {s now : Store} {q : Place} {k : Nat}
    (h : RowKept.SameHead (s.get? (q.below [k])) (now.get? (q.below [k]))) :
    wordAt s q k = wordAt now q k := by
  unfold wordAt
  generalize s.get? (q.below [k]) = a at h ⊢
  generalize now.get? (q.below [k]) = b at h ⊢
  cases h <;> rfl

/-- An edit that changes the descriptor without replacing the storage
must be a write to one of the three words. -/
private theorem changed_word {d : RowRun C P Ty} (x : RowAccess d)
    (off : x.access.writes = true → x.access.place.covers q ≠ true)
    (changed : descriptor x.before q ≠ descriptor x.after q) :
    x.access.kind ≠ .read ∧ ∃ n, n ≠ Layout.slots ∧ x.access.place = q.below [n] := by
  rcases x.advance.storeEffect with ⟨same, _⟩ | ⟨_, put, nr, _⟩
  · exact (changed (by rw [same])).elim
  refine ⟨nr, ?_⟩
  apply Classical.byContradiction
  intro miss
  have word (n : Nat) (ne : n ≠ Layout.slots) : wordAt x.before q n = wordAt x.after q n := by
    refine same_word (RowKept.Edit.head (.inr ⟨_, put⟩) ?_)
    intro h
    rcases cover_one h with above | eq
    · exact off (by simp [Access.writes, nr]) above
    · exact miss ⟨n, ne, eq⟩
  apply changed
  unfold descriptor
  rw [word Layout.len (by decide), word Layout.head (by decide), word Layout.cap (by decide)]

/-- If an earlier write changed the root without covering the target,
it cannot be an atomic begin, which only writes whole bindings. -/
theorem no_begin_of_changed_root (d : RowInput C P Ty)
    (off : ∀ p, EarlierWrite d.events i p → p.covers q ≠ true)
    (changed : ¬ ∀ a ∈ (RowEvent.accesses d.events).take i, a.place.root = q.root → a.kind = .read) :
    d.node.beginsAtomic = false := by
  apply Bool.eq_false_iff.mpr
  intro begins
  apply changed
  intro a mem same
  by_cases rd : a.kind = .read
  · exact rd
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  rw [List.length_take] at lt
  have earlier : j < i := by omega
  rw [List.getElem?_take_of_lt earlier] at at_
  obtain ⟨x, idx⟩ := d.toRowRun.access_at j (List.getElem?_eq_some_iff.mp at_).1
  have listed := x.traceAccess
  rw [idx] at listed
  obtain rfl := Option.some.inj (at_.symm.trans listed)
  apply False.elim
  apply off _ ⟨j, earlier, _, at_, by simp [Access.writes, rd], rfl⟩
  obtain ⟨e, mem, isBegin⟩ := List.any_eq_true.mp begins
  cases e with
  | atomicBegin name p guard =>
    obtain ⟨_, _, whole, _⟩ := (RowShares.begin_write d (d.toRowRun.atomic_only mem) x rd).1
    exact ov_covers_iff.mpr ⟨same.symm, by rw [whole]; exact ⟨_, rfl⟩⟩
  | _ => simp at isBegin

/-- A take's last slot was formed at its input, ruling out a segmented base. -/
private theorem take_plain {d : RowRun C P Ty} {pre : List (Ev Ty)} {op : RPlace Ty}
    {dest : String} {prior : List RowEvent} (k : d.TakeAccesses pre op dest s prior) :
    d.R.tc.segmented k.windowTy = false := by
  obtain ⟨_, selected, _⟩ := k.slot
  unfold formationStep at selected
  split at selected
  · rename_i ok
    have shape := (Bool.and_eq_true_iff.mp ok).2
    cases eq : d.R.tc.segmented k.windowTy with
    | false => rfl
    | true => simp [Sel.stepShaped, Sel.lenShaped, eq] at shape
  · contradiction

def SegmentExtents (extent : Owned → Nat → Option (Nat × Nat)) (q : Place) (s now : Store) : Prop :=
  ∀ v, now.get? q = some (.owned v) →
    ∃ u, s.get? q = some (.owned u) ∧ ∀ n, extent u n = extent v n

/-- Even a slot consumption can change a sibling of the selected path.
Only replacement on the path can change the type of the storage itself. -/
theorem prefix_storage_at (d : RowInput C P Ty) (noBegin : d.node.beginsAtomic = false)
    (quiet : ∀ p, EarlierWrite d.events i p → p.covers q ≠ true)
    (bound : i ≤ (RowEvent.accesses d.events).length) {j : Nat} (le : j ≤ i)
    (here : d.snapshot j = some now) :
    RowEdit.storageAt d.R.tc now (d.R.rootTy d.st.frames now) q =
      RowEdit.storageAt d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) q := by
  induction j generalizing now with
  | zero =>
    have entry : d.snapshot 0 = some d.m.store := rfl
    rw [Option.some.inj (here.symm.trans entry)]
  | succ j ih =>
    obtain ⟨x, idx⟩ := d.toRowRun.access_at j (Nat.le_trans le bound)
    have before : d.snapshot (RowEvent.accesses x.prior).length = some x.before := x.path.storeBefore
    have after := x.snapshot_after
    rw [idx] at before after
    rw [Option.some.inj (here.symm.trans after), RowShares.access_types d noBegin x]
    refine Eq.trans ?_ (ih (by omega) before)
    rcases x.advance.storeEffect with ⟨same, _⟩ | ⟨_, put, nr, _⟩
    · rw [same]
    apply RowEdit.storageAt_put put
    intro cover
    exact (quiet _ ⟨(RowEvent.accesses x.prior).length, by omega,
      x.access, x.traceAccess, by simp [Access.writes, nr], rfl⟩ cover).elim

/-- Follow every descriptor edit through the prefix. A changed length
goes back to the take's first read, so the old descriptor and subscript
are those of the same operation as the indexed slot consumption. -/
theorem CrossedSlots.prefix (d : RowInput C P Ty) {t : Ty}
    (noBegin : d.node.beginsAtomic = false)
    (typed : RowEdit.storageAt d.R.tc d.m.store (d.R.rootTy d.st.frames d.m.store) q = some t)
    (quiet : ∀ p, EarlierWrite d.events i p → p.covers q ≠ true)
    (bound : i ≤ (RowEvent.accesses d.events).length) (atEnd : d.snapshot i = some now) :
    CrossedSlots (d.R.tc.subscript t) d.events i q d.m.store now ∧
      (d.R.tc.segmented t = true → SegmentExtents (d.R.tc.segmentExtent t) q d.m.store now) := by
  have upto : ∀ j ≤ i, ∀ u, d.snapshot j = some u →
      CrossedSlots (d.R.tc.subscript t) d.events i q d.m.store u ∧
      (d.R.tc.segmented t = true → SegmentExtents (d.R.tc.segmentExtent t) q d.m.store u) := by
    intro j
    induction j using Nat.strongRecOn with
    | _ j ih =>
      intro le u here
      cases j with
      | zero =>
        have entry : d.snapshot 0 = some d.m.store := rfl
        obtain rfl := Option.some.inj (here.symm.trans entry)
        exact ⟨.same rfl, fun _ v get => ⟨v, get, fun _ => rfl⟩⟩
      | succ j =>
        obtain ⟨x, idx⟩ := d.toRowRun.access_at j (Nat.le_trans le bound)
        have before : d.snapshot (RowEvent.accesses x.prior).length = some x.before := x.path.storeBefore
        have after := x.snapshot_after
        rw [idx] at before after
        obtain rfl := Option.some.inj (here.symm.trans after)
        have off : x.access.writes = true → x.access.place.covers q ≠ true := fun wr =>
          quiet _ ⟨(RowEvent.accesses x.prior).length, by omega, x.access, x.traceAccess, wr, rfl⟩
        obtain ⟨prev, segments⟩ := ih j (Nat.lt_succ_self _) (by omega) x.before before
        have storage := (prefix_storage_at d noBegin quiet bound (j := j) (by omega) before).trans typed
        constructor
        case right =>
          intro segmented v get
          rcases x.advance.storeEffect with ⟨same, _⟩ | ⟨_, put, nr, _⟩
          · rw [same] at get
            exact segments segmented v get
          have classified : RowEdit.classified d.R.tc x.before (d.R.rootTy d.st.frames x.before)
              x.access (fun p _ => p = q) := by
            by_cases whole : x.access.place.path = []
            · exact .inr (.inl whole)
            rcases WaysKept.typed_or_shorten d x nr whole with typed' | ⟨pre, op, dest, s, prior, k, pos, _⟩
            · exact .inr (.inr (.inl typed'))
            obtain ⟨before', access⟩ := RowPop.matching_access (pos.trans k.shortenIndex.symm)
            obtain ⟨a, base⟩ := RowPop.shorten_storage (d := d) k
            rw [before', access]
            refine .inr (.inr (.inr ⟨k.window, a, k.shortenKind, k.shortenPlace, base, ?_⟩))
            intro _ eq
            change k.window = q at eq
            have startStore : d.snapshot (RowEvent.accesses k.len.prior).length = some k.len.before :=
              k.len.path.storeBefore
            rw [k.lenIndex, k.lenStore] at startStore
            have old := (prefix_storage_at d noBegin quiet bound (j := k.start) (by omega) startStore).trans typed
            rw [← eq] at old
            have sameTy := Option.some.inj (old.symm.trans (RowPop.take_storage (d := d) k))
            rw [sameTy, take_plain k] at segmented
            contradiction
          obtain ⟨v', get', edit⟩ := RowEdit.slot_edit_of_put storage classified nr put
            (Bool.eq_false_iff.mpr (off (by simp [Access.writes, nr]))) v get
          obtain ⟨u, initial, eq⟩ := segments segmented v' get'
          exact ⟨u, initial, fun n => (eq n).trans (edit.extent (RowEditAccess.lawful d) segmented n)⟩
        by_cases same : descriptor x.before q = descriptor x.after q
        · exact prev.trans (.same same)
        obtain ⟨nr, n, word, place⟩ := changed_word x off same
        obtain ⟨_, pre, op, dest, s, prior, k, eq, pos, ⟨post, events⟩, start, atLen⟩ :=
          WaysKept.word_take d x nr storage word place
        have atStart : d.snapshot (RowEvent.accesses k.len.prior).length = some k.len.before := k.len.path.storeBefore
        rw [k.lenIndex, k.lenStore] at atStart
        have base := (prefix_storage_at d noBegin quiet bound (j := k.start) (by omega) atStart).trans typed
        obtain ⟨earlier, _⟩ := ih k.start (by omega) (by omega) s atStart
        have actual := RowPop.take_storage (d := d) k
        rw [← eq] at actual
        have ty := Option.some.inj (base.symm.trans actual)
        have last := k.shorten.snapshot_after
        rw [k.shortenIndex, ← pos, idx] at last
        have ends := Option.some.inj (after.symm.trans last)
        obtain ⟨_, _, _, input, output⟩ := pop_descriptor k (pop_length k events start atLen)
        apply earlier.trans
        rw [eq, ty, ends]
        exact CrossedSlots.take k (by omega) input output
  exact upto i (Nat.le_refl _) now atEnd

end Kernel.DescribeProof.Returns
