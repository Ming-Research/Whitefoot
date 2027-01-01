module

public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.ConcurrencyProof.HandleRoom
public import Whitefoot.DescribeProof.Others
public import Whitefoot.DescribeProof.Since
public import Whitefoot.DescribeProof.WaysKept.Words
public import Whitefoot.OwnProofs.CallBegins
public import Whitefoot.OwnProofs.HostSites
public import Whitefoot.OwnProofs.PassedFits

/-!
# What a call leaves of the words of its caller's windows (#2136)

Where a window's slots lie is told by the start and the capacity in its
descriptor [WIN-1]. No operation writes one of them by itself. This module says
so of a whole call: of a storage in a root there before the call, a word that is
neither the slots nor the length is at the callee's return what it was at the
call, or an event of the call wrote or consumed the storage or a place above it
(`call_word`). Such an event ends each reference into the storage [REF-2], so
above a reference still valid after the call the word is the same.

A write of the call in such a root is one of four kinds. A row makes it, and a
row writes no such word (`written_word`). A return writes a place the calling
row saved, or the host one that a host call names. Those places have a type, and
no part of a storage has one (`saved_off`, `host_off`). A step of another strand
writes no root the caller names.
-/

@[expose] public section


namespace Kernel.WaysKept

open CallWrites StepHeads
open FrameStep (Edits)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' n : Machine P}
  {s : StrandId} {st : Strand P} {f k : Frame P} {callers rest gs : List (Frame P)} {store : Store}
  {evs : List RowEvent} {w : Ongoing R.run} {p : Place} {i : Nat} {T : Ty}

/-- The bindings of the statements that wait below the call are there before it,
and the call may write in none of them. They tell the types of the states those
statements hold open. -/
def BindersKept (w : Ongoing R.run) : Prop :=
  ∀ k ∈ w.below, ∀ fk jk bk, R.nodeOf k.point = some (fk, jk) → R.prog[fk]? = some bk →
    ∀ x ∈ bk.atomicBinders, w.Old (.binding k.act x) ∧ ∀ c, w.chosen c → c.root ≠ .binding k.act x

/-- A row's accesses replace the storage at `p`: one writes or consumes a place
at or above it. -/
def ReplacedBy (evs : List RowEvent) (p : Place) : Prop :=
  ∃ b ∈ RowEvent.accesses evs, b.kind ≠ .read ∧ b.place.covers p = true

/-- While the call runs, `p` is a storage of the type `T`, and no place a host
call of the call's strand names is its word `i`. -/
structure WordHeld (w : Ongoing R.run) (p : Place) (i : Nat) (T : Ty) (m : Machine P) : Prop where
  during : w.At m
  stands : Standing p.root m.store
  storage : RowEdit.storageAt R.tc m.store (R.run.rootTy w.below m.store) p = some T
  hosts : ∀ y, m.strand? w.call.strand = some y → ∀ k d ws q u, y.mode = .host k d ws q u →
    ∀ x ∈ d :: ws, (p.below [i]).covers x = false

/-! ## Types over the whole stack -/

/-- A storage the lower frames of a stack type has the same type over all of
them. -/
private theorem storage_above (reach : R.run.Reached m) (found : m.strand? s = some st) (low : gs <:+ st.frames)
    (storage : RowEdit.storageAt R.tc m.store (R.run.rootTy gs m.store) p = some T) :
    RowEdit.storageAt R.tc m.store (R.run.rootTy st.frames m.store) p = some T := by
  obtain ⟨U, type⟩ := RowHeldFit.root_typed (RowEdit.storage_facts storage).1
  have types := type.trans (WaitingKept.root_suffix reach (List.mem_of_find?_eq_some found) low type).symm
  exact (RowOperands.storageAt_congr (q := p) rfl types).symm.trans storage

/-- A place saved for a call's result has a type, so it is no part of a storage. -/
private theorem saved_off (reach : R.run.Reached m) (history : R.run.AgreedRun m) (live : m.ended = none)
    (found : m.strand? s = some st) (frames : st.frames = k :: f :: rest) {d : Place} (hd : d ∈ k.dests)
    (storage : RowEdit.storageAt R.tc m.store (R.run.rootTy st.frames m.store) p = some T)
    (word : i ≠ Layout.slots) (nc : ∀ c, p.root ≠ .constant c) : (p.below [i]).covers d = false := by
  refine Bool.eq_false_iff.mpr fun over => ?_
  have all := history.agree.2 live s st found
  rw [frames] at all
  obtain ⟨_, waiting⟩ := all
  obtain ⟨_, _, pending, _⟩ := waiting
  obtain ⟨_, _, t, _, _, _, position⟩ := pending.ready d hd
  unfold pendingPosition at position
  have typed := (Bool.and_eq_true_iff.mp position).1
  have low : (f :: rest) <:+ st.frames := by
    rw [frames]
    exact List.suffix_cons _ _
  have root := WaitingKept.suffix_root reach (List.mem_of_find?_eq_some found) low typed
  have fixed : ∀ c, d.root ≠ .constant c := fun c at' => nc c ((ov_covers_iff.mp over).1.symm.trans at')
  have address : RowEdit.addressTy R.tc m.store (R.run.rootTy st.frames m.store) d = some t :=
    (RowOperands.addressTy_congr rfl root).trans (CallFill.address_of_typed fixed typed)
  exact Bool.false_ne_true ((RowEditAccess.word_apart storage word address).symm.trans over)

/-- So has each place a host call names, for its outcome or for a value the host
gives. -/
private theorem host_off (reach : R.run.Reached m) (history : R.run.AgreedRun m) (live : m.ended = none)
    (found : m.strand? s = some st) (pending : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = f :: callers) {name : String} {args : List Owned} {waits : Bool} {dest : Place}
    {writes : List Place} {next : P}
    (res : R.result m st f = .ok store evs (.host name args waits dest writes next))
    (storage : RowEdit.storageAt R.tc m.store (R.run.rootTy st.frames m.store) p = some T)
    (word : i ≠ Layout.slots) (notLen : i ≠ Layout.len) (nc : ∀ c, p.root ≠ .constant c) {q : Place}
    (hq : q ∈ dest :: writes) : (p.below [i]).covers q = false ∨ ReplacedBy evs p := by
  have run : R.run.Running m s st f := ⟨⟨reach.2.2.1, rfl, Realized.run_calm⟩, live, found, pending, mode, callers, stack⟩
  obtain ⟨fn, j, b, node, a, out, here⟩ := SharesKept.at_of_outside reach run res
  let d : RowDone C P Ty := SharesKept.contextOf reach history run stack res here
  obtain ⟨h⟩ := HostPlaces.host_call d (show d.ctl = .host name args waits dest writes next from rfl)
  rcases row_storage d storage word notLen (HostSites.quiet h) with ⟨x, ne, over⟩ | now
  · exact .inr ⟨x.access, RowKept.access_mem (d := d.toRowContext.toInput) x, ne, over⟩
  refine .inl (Bool.eq_false_iff.mpr fun over => ?_)
  have typed : ∃ t, RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) q = some t := by
    rcases List.mem_cons.mp hq with rfl | mem
    · obtain ⟨t, _, position, _⟩ := HostSites.dest_ready stack h
      unfold pendingPosition at position
      exact ⟨t, CallFill.address_of_typed (fun c at' => nc c ((ov_covers_iff.mp over).1.symm.trans at'))
        (Bool.and_eq_true_iff.mp position).1⟩
    · rw [h.written] at mem
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
      obtain ⟨t, _, _, _, _, address⟩ := h.address hy
      exact ⟨t, address⟩
  obtain ⟨t, address⟩ := typed
  exact Bool.false_ne_true ((RowEditAccess.word_apart now word address).symm.trans over)

/-- A row that writes at the word or below it has replaced the storage. -/
private theorem row_off (reach : R.run.Reached m) (history : R.run.AgreedRun m) (live : m.ended = none)
    (found : m.strand? s = some st) (pending : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = f :: callers) {ctl : Control P} (res : R.result m st f = .ok store evs ctl)
    (storage : RowEdit.storageAt R.tc m.store (R.run.rootTy st.frames m.store) p = some T)
    (word : i ≠ Layout.slots) (notLen : i ≠ Layout.len) {a : Access} (mem : a ∈ RowEvent.accesses evs)
    (ne : a.kind ≠ .read) (place : (p.below [i]).covers a.place = true) : ReplacedBy evs p := by
  have run : R.run.Running m s st f := ⟨⟨reach.2.2.1, rfl, Realized.run_calm⟩, live, found, pending, mode, callers, stack⟩
  obtain ⟨fn, j, b, node, i', out, here⟩ := SharesKept.at_of reach run res
  let d : RowDone C P Ty := SharesKept.contextOf reach history run stack res here
  obtain ⟨x, rfl⟩ := SelectionKept.access_of d.toRowRun mem
  obtain ⟨y, nr, over⟩ := written_word d.toRowContext.toInput storage word notLen x ne place
  exact ⟨y.access, RowKept.access_mem (d := d.toRowContext.toInput) y, nr, over⟩

/-! ## One step -/

omit [DecidableEq Ty] in
/-- Writes none of which meets a place leave it. -/
private theorem edits_get {S : Place → Option Held → Prop} {r : Root} {t u : Store} {q : Place} (edits : Edits S r t u)
    (root : q.root = r) (off : ∀ z v, S z v → z.overlaps q = false) : u.get? q = t.get? q := by
  induction edits with
  | refl => rfl
  | put _ here _ put ih => exact (StateProof.get?_put_apart put (off _ _ here)).trans ih
  | same _ eq ih => exact (FrameStep.get?_of_root (by rw [root]; exact eq)).trans ih

omit [DecidableEq Ty] in
private theorem storage_edits {tc : TypeCells Ty} {rt : Root → Option Ty} {S : Place → Option Held → Prop}
    {t u : Store} (edits : Edits S p.root t u) (off : ∀ q v, S q v → q.covers p ≠ true) :
    RowEdit.storageAt tc u rt p = RowEdit.storageAt tc t rt p := by
  induction edits with
  | refl => rfl
  | put _ here _ put ih => exact (RowEdit.storageAt_put put fun c => absurd c (off _ _ here)).trans ih
  | same _ eq ih => exact (RowOperands.storageAt_congr (q := p) eq rfl).trans ih

theorem WordHeld.top (h : WordHeld w p i T m) (reach : R.run.Reached m) (found : m.strand? w.call.strand = some st) :
    RowEdit.storageAt R.tc m.store (R.run.rootTy st.frames m.store) p = some T := by
  obtain ⟨above, g, shape, _⟩ := h.during.parts found
  exact storage_above reach found ⟨above ++ [g], by rw [shape]; simp⟩ h.storage

/-- The types of the frames that wait below the call are the same where the
bindings of their statements are. -/
private theorem below_types (at' : w.At m) (reach : R.run.Reached m) (binders : BindersKept w)
    (still : ∀ r, w.Old r → (∀ c, w.chosen c → c.root ≠ r) → Standing r m.store →
      m'.store.root? r = m.store.root? r) : R.run.rootTy w.below m'.store = R.run.rootTy w.below m.store := by
  refine WaitingKept.rootTy_same fun k hk fk jk bk point body x hx => ?_
  obtain ⟨old, off⟩ := binders k hk fk jk bk point body x hx
  refine still _ old off fun act name eq => ?_
  obtain ⟨rfl, _⟩ := Root.binding.inj eq
  obtain ⟨y, above, g, found, frames, _⟩ := at'.stack
  exact reach.2.2.1.frameLive found (by rw [frames]; simp [hk])

/-- A step none of whose events covers the storage or its word keeps both. -/
theorem WordHeld.after (h : WordHeld w p i T m) (reach : R.run.Reached m) (binders : BindersKept w)
    (old : w.Old p.root) {number : Nat} {le : w.call.act.2 ≤ number}
    (next : (w.atNumber number le).At m') (rel : FrameStep.Rel s m m')
    (moves : ∀ r, w.Old r → Standing r m.store →
      Standing r m'.store ∧ Edits (WritesUnder.Under w.chosen) r m.store m'.store)
    (clean : ¬ Covered (stepEvents m m') p)
    (off : ∀ e ∈ stepEvents m m', ∀ a, e.kind = .access a → a.kind ≠ .read → (p.below [i]).covers a.place = false)
    (hosts : ∀ y, m'.strand? w.call.strand = some y → ∀ k d ws q u, y.mode = .host k d ws q u →
      ∀ x ∈ d :: ws, (p.below [i]).covers x = false) :
    WordHeld (w.atNumber number le) p i T m' ∧ m'.store.get? (p.below [i]) = m.store.get? (p.below [i]) := by
  have stands := (moves _ old h.stands).1
  have edits := rel.edits p.root fun act name eq => ⟨h.stands act name eq, stands act name eq⟩
  have away : ∀ q v, FrameStep.WrittenAt (stepEvents m m') q v → q.covers p ≠ true := by
    rintro q v ⟨e, he, x, kind, writes, rfl, _⟩ over
    exact clean ⟨e, he, x, kind, writes, over⟩
  have types := below_types (m' := m') h.during reach binders fun r old off there =>
    CallKeeps.edits_none (moves r old there).2 fun q _ ⟨c, hc, over⟩ same =>
      off c hc ((ov_covers_iff.mp over).1.symm.trans same)
  refine ⟨⟨next, stands, ?_, hosts⟩, edits_get edits rfl ?_⟩
  · show RowEdit.storageAt R.tc m'.store (R.run.rootTy w.below m'.store) p = some T
    rw [types, storage_edits edits away]
    exact h.storage
  · intro q v here
    have inside : (p.below [i]).covers q = false := by
      obtain ⟨e, he, x, kind, writes, rfl, _⟩ := here
      exact off e he x kind fun read => by simp [Access.writes, read] at writes
    refine Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr fun over => ?_, inside⟩
    rcases cover_one over with above | place
    · exact away q v here above
    · rw [place, ov_covers_refl] at inside
      cases inside

/-- No event of the call's own step, or of the host's production for it, is at
or below the word, where no row it ran replaced the storage. -/
theorem WordHeld.off (h : WordHeld w p i T m) (old : w.Old p.root) (nc : ∀ c, p.root ≠ .constant c)
    (word : i ≠ Layout.slots) (notLen : i ≠ Layout.len) (reach : R.run.Reached m) (history : R.run.AgreedRun m)
    (live : m.ended = none)
    (kept : ∀ {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
      {ctl : Control P}, m.strand? w.call.strand = some st → st.pending = [] → st.mode = .run →
        st.frames = f :: callers → R.result m st f = .ok store evs ctl → ¬ ReplacedBy evs p)
    {e : Event} (leaves : w.Leaves m m' e) {a : Access} (kind : e.kind = .access a) (ne : a.kind ≠ .read) :
    (p.below [i]).covers a.place = false := by
  refine Bool.eq_false_iff.mpr fun place => ?_
  rcases leaves.source with apart | ⟨st, f, callers, store, evs, ctl, ev, _, found, pending, mode, stack, res, mem, made⟩ |
    ⟨st, k, above, g, d, found, stack, hd, made⟩ | ⟨q, ⟨st, found, making | waiting⟩, made⟩
  · exact apart.2.1 a kind ne (.inl (by rw [(ov_covers_iff.mp place).1]; exact old))
  · have mem : a ∈ RowEvent.accesses evs := by
      rw [kind] at made
      cases ev with
      | access x u =>
        cases made
        exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩
      | refBind => cases made
    exact kept found pending mode stack res
      (row_off reach history live found pending mode stack res (h.top reach found) word notLen mem ne place)
  · rw [kind] at made
    cases made
    cases above with
    | nil =>
      exact Bool.false_ne_true ((saved_off reach history live found stack hd (h.top reach found) word nc).symm.trans place)
    | cons z above =>
      exact Bool.false_ne_true ((saved_off reach history live found stack hd (h.top reach found) word nc).symm.trans place)
  · obtain ⟨f, callers, store, evs, name, args, waits, d, ws, next, _, pending, mode, stack, res, hq⟩ := making
    rw [kind] at made
    cases made
    exact (host_off reach history live found pending mode stack res (h.top reach found) word notLen nc hq).elim
      (fun no => Bool.false_ne_true (no.symm.trans place)) (kept found pending mode stack res)
  · obtain ⟨k, d, ws, q', u, mode, hq⟩ := waiting
    rw [kind] at made
    cases made
    exact Bool.false_ne_true ((h.hosts st found k d ws q' u mode q hq.1).symm.trans place)

/-- **A step of the call keeps the word**, or one of its events covers the
storage. -/
theorem WordHeld.step (h : WordHeld w p i T m) (binders : BindersKept w) (old : w.Old p.root)
    (nc : ∀ c, p.root ≠ .constant c) (word : i ≠ Layout.slots) (notLen : i ≠ Layout.len) (reach : R.run.Reached m)
    (after : R.run.Reached m') (ends : m'.ended = none) {src : StepSource} (step : stepAt R.code R.env m src = some m')
    (deep : ∀ st, m'.strand? w.call.strand = some st → w.call.depth < st.frames.length) :
    Covered (stepEvents m m') p ∨
      ((∃ k le, WordHeld (w.atNumber k le) p i T m') ∧
        m'.store.get? (p.below [i]) = m.store.get? (p.below [i])) := by
  by_cases covered : Covered (stepEvents m m') p
  · exact .inl covered
  refine .inr ?_
  have one : ReachesAbove R.code R.env w.call.strand w.call.depth m m' := .step _ _ _ src step deep (.refl _)
  obtain ⟨number, le, next⟩ := h.during.forward reach (after.edge reach.2.2.1 step) step deep
  suffices WordHeld (w.atNumber number le) p i T m' ∧
      m'.store.get? (p.below [i]) = m.store.get? (p.below [i]) from ⟨⟨number, le, this.1⟩, this.2⟩
  have live : m.ended = none := goes_before reach.2.2.1 (Realized.run_passesAbove.mpr one) ends
  have history : R.run.AgreedRun m := allAgree_of_agreeing returnAgrees R.run m reach
  have rel := FrameStep.stepAt_rel (reach.2.2.1.inv) step
  obtain ⟨st, above, g, found, shape, _⟩ := h.during.stack
  by_cases mine : src = .strand w.call.strand
  · subst mine
    have byStep : stepBy R.code R.env m w.call.strand = some m' := step
    have from_ : R.run.StepFrom m w.call.strand st m' :=
      ⟨reach, history.agree, found, byStep, history.share, history, after.edge reach.2.2.1 step, step⟩
    obtain ⟨new, grows, all⟩ := h.during.events from_ deep fun _ => ends
    have events : stepEvents m m' = new := StepCounts.stepEvents_append (by rw [grows]; simp)
    have kept : ∀ {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
        {ctl : Control P}, m.strand? w.call.strand = some st → st.pending = [] → st.mode = .run →
          st.frames = f :: callers → R.result m st f = .ok store evs ctl → ¬ ReplacedBy evs p := by
      rintro st f callers store evs ctl found pending mode stack res ⟨b, mem, ne, over⟩
      obtain ⟨e, he, kind⟩ := HandleRoom.row_events (Realized.run_at.mp reach.2.2.1) byStep found pending mode stack res mem
      refine covered ⟨e, he, _, kind, ?_, over⟩
      show b.writes = true
      cases hk : b.kind with
      | read => exact (ne hk).elim
      | write => simp [Access.writes, hk]
      | consume => simp [Access.writes, hk]
    refine h.after reach binders old next rel (fun r old there => ?_) covered (fun e he a kind ne => ?_) ?_
    · obtain ⟨stands, edits, _⟩ := h.during.move from_ deep (fun _ => ends) old there
      exact ⟨stands, edits⟩
    · rw [events] at he
      exact h.off old nc word notLen reach history live kept (all e he) kind ne
    · intro y there k d ws q u mode x hx
      have mem : y ∈ m'.strands := List.mem_of_find?_eq_some there
      rcases HostCalls.step_waits reach.1 reach.2.2.1 byStep
          (fun _ hy waits => HostCalls.idle reach.1 reach.2.2.1 hy waits) mem ⟨_, _, _, _, _, mode⟩ with
        ⟨_, ne⟩ | ⟨z, f, callers, store, evs, name, args, dest, writes, next, made, rfl⟩
      · exact (ne (ExitOthers.strand_id there)).elim
      · cases (show (Mode.host (m.counts f.origin).hostCalls dest writes next none : Mode P) = .host k d ws q u
          from mode)
        have run := made.running
        have res : R.result m z f = .ok store evs (.host name args true d ws q) := made.row
        exact (host_off reach history live run.2.2.1 run.2.2.2.1 run.2.2.2.2.1 made.frames res
          (h.top reach run.2.2.1) word notLen nc hx).resolve_right
          (kept run.2.2.1 run.2.2.2.1 run.2.2.2.2.1 made.frames res)
  by_cases given : src = .host w.call.strand
  · subst given
    obtain ⟨_, new, grows, all⟩ := h.during.production reach step
    have events : stepEvents m m' = new := StepCounts.stepEvents_append (by rw [grows]; simp)
    obtain ⟨z, k, dest, writes, resume, _, found', _, _, _, waits, strands⟩ := HostCalls.produced_strands step
    refine h.after reach binders old next rel (fun r old there => ?_) covered (fun e he a kind ne => ?_) ?_
    · obtain ⟨stands, edits, _⟩ := h.during.produce reach step old there
      exact ⟨stands, edits⟩
    · rw [events] at he
      refine h.off old nc word notLen reach history live (fun found'' _ mode _ _ => ?_) (all e he) kind ne
      obtain rfl := Option.some.inj (found'.symm.trans found'')
      rw [waits] at mode
      cases mode
    · intro y there k' d ws q u mode
      have now := Strands.strandAt_setL_self (xs := m.strands)
        (st := { z with mode := .host k dest writes resume (some (R.env.inputs.hostOutcome z.origin k)) }) found' rfl
      rw [← strands] at now
      obtain rfl := Option.some.inj (now.symm.trans there)
      cases mode
      exact h.hosts z found' _ _ _ _ _ waits
  -- A step of another strand changes no root the call's strand reads.
  have same := DescribeProof.Others.source_keeps reach history (after.edge reach.2.2.1 step) step mine given found
    (by rw [shape]; simp)
  have reads : ∀ r, w.Old r → m'.store.root? r = m.store.root? r := fun r old =>
    same.root r (kept_readable h.during reach live found (.inl old))
  have types := below_types (m' := m') h.during reach binders fun r old _ _ => reads r old
  refine ⟨⟨next, ?_, ?_, ?_⟩, ?_⟩
  · intro act name eq
    have read := kept_readable h.during reach live found (.inl old)
    rw [eq] at read
    exact (same.act act name read).mpr (h.stands act name eq)
  · show RowEdit.storageAt R.tc m'.store (R.run.rootTy w.below m'.store) p = some T
    rw [types]
    exact (RowOperands.storageAt_congr (q := p) (reads _ old) rfl).trans h.storage
  · intro y there
    exact h.hosts y ((DescribeProof.record_kept reach found mine given step ends).symm.trans there)
  · exact FrameStep.get?_of_root (q := p.below [i]) (reads _ old)

/-- **The call keeps the word as far as it goes**, or one of its events covers
the storage. -/
theorem WordHeld.steps (h : WordHeld w p i T m) (binders : BindersKept w) (old : w.Old p.root)
    (nc : ∀ c, p.root ≠ .constant c) (word : i ≠ Layout.slots) (notLen : i ≠ Layout.len)
    (start : R.run.At m)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n) (reach : R.run.Reached n) (live : n.ended = none) :
    Covered (stepEvents m n) p ∨
      ((∃ k le, WordHeld (w.atNumber k le) p i T n) ∧
        n.store.get? (p.below [i]) = m.store.get? (p.below [i])) := by
  suffices ∀ k le, WordHeld (w.atNumber k le) p i T m → Covered (stepEvents m n) p ∨
      ((∃ j hj, WordHeld (w.atNumber j hj) p i T n) ∧
        n.store.get? (p.below [i]) = m.store.get? (p.below [i])) from this _ (Nat.le_refl _) h
  clear h
  induction path with
  | refl => exact fun k le h => .inr ⟨⟨k, le, h⟩, rfl⟩
  | step m m' n src step deep rest ih =>
    intro k le h
    have above := Realized.run_passesAbove.mpr rest
    have here : R.run.Reached m :=
      reach.earlier start (CallScope.reaches_of_above (Realized.run_passesAbove.mpr (.step _ _ _ src step deep rest)))
    have next : R.run.Reached m' := reach.earlier (start.tail step) (CallScope.reaches_of_above above)
    have inv := here.2.2.1.inv
    have rel := FrameStep.stepAt_rel inv step
    have events := (StepHeads.Path.of_rel rel).events (StepHeads.reaches_path rest.reaches rel.now)
    rcases h.step binders old nc word notLen here next (goes_before next.2.2.1 above live) step deep with
      ⟨e, he, more⟩ | ⟨⟨j, hj, held⟩, first⟩
    · exact .inl ⟨e, by rw [events]; exact List.mem_append_left _ he, more⟩
    · rcases ih (start.tail step) reach live j (Nat.le_trans le hj) held with ⟨e, he, more⟩ | ⟨last, second⟩
      · exact .inl ⟨e, by rw [events]; exact List.mem_append_right _ he, more⟩
      · exact .inr ⟨last, second.trans first⟩

/-! ## A whole call -/

/-- The bindings of the statements that wait below a call its row checked are ones
the callee may not write: a binding a frame holds a state by is none of its live
owners. -/
theorem begun_binders {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    (h : CallWrites.Begun w m before args) (checked : Checked w before args rt) : BindersKept w := by
  obtain ⟨y, g, run, act⟩ := h.running
  have reach := h.reached
  have history := allAgree_of_agreeing returnAgrees R.run m reach
  obtain ⟨_, live, found, pending, mode, cs, stack⟩ := run
  obtain ⟨above, g', shape, act', ⟨_, point⟩, _⟩ := h.under.parts found
  have order := WaitingWrites.order_of reach live found
  rw [stack] at order shape
  obtain ⟨rfl, rfl⟩ := (front_order shape order.acts).2.2.2 (act.trans act'.symm)
  obtain ⟨_, below⟩ := List.cons.inj shape
  subst below
  have waiting : R.run.SuspendedAgree m y.frames [] g w.below := by
    have all := history.agree.2 live _ y found
    rw [Strand.awaited_run mode, pending, stack] at all
    obtain ⟨_, low⟩ := all
    rw [stack]
    exact low
  have writes : ∀ c, w.chosen c → WaitingWrites.Writes R.run m id g c := by
    intro c hc
    obtain ⟨e, inRow, cat, v, passed, sel⟩ := checked.writes c hc
    refine ⟨w.call.fn, w.body, by simp [NodeMap.functionAt, point], h.under.body, ?_⟩
    show c ∈ writeEntryPlaces m.store w.body g.act
    rw [act]
    refine List.mem_flatMap.mpr ⟨e, inRow, ?_⟩
    simp only [cat, beq_self_eq_true, ↓reduceIte]
    rw [h.root passed]
    exact sel
  intro k hk fk jk bk at' body x hx
  refine ⟨?_, fun c hc => ?_⟩
  · have later := (List.pairwise_cons.mp order.acts).1 k hk
    rw [act] at later
    exact ⟨later.1, by rw [h.first]; exact later.2⟩
  · exact CallKeeps.writes_dead reach _ _ _ waiting order.tail (.inl ⟨c, writes c hc, ov_covers_refl c⟩) k hk x
      (CallKeeps.ref_dead reach at' body (.inl (Guards.binder_ref reach.1.2.2.2.1 body hx)))

/-- **A call keeps where the slots of its caller's windows lie.** From the
machine at which the callee begins to the end of its last row, a word of a
storage in a root there before the call, neither its slots nor its length, keeps
its value, or an event writes or consumes a place at or above the storage. -/
theorem call_word {before : Store} {args : List (String × Held)} {rt : Root → Option Ty}
    {out : List Owned} (h : CallWrites.Begun w m before args) (checked : Checked w before args rt)
    (path : ReachesAbove R.code R.env w.call.strand w.call.depth m n) (reach : R.run.Reached n)
    (run : R.run.Running n w.call.strand st f) (res : R.result n st f = .ok store evs (.ret out))
    (old : w.Old p.root) (stands : Standing p.root m.store) (nc : ∀ c, p.root ≠ .constant c)
    (storage : RowEdit.storageAt R.tc m.store (R.run.rootTy w.below m.store) p = some T)
    (word : i ≠ Layout.slots) (notLen : i ≠ Layout.len) :
    Covered (stepEvents m (n.afterRow w.call.strand store evs)) p ∨
      store.get? (p.below [i]) = m.store.get? (p.below [i]) := by
  have inv := h.reached.2.2.1.inv
  have invₙ := reach.2.2.1.inv
  have way : StepHeads.Path m n := StepHeads.reaches_path path.reaches inv
  have last : StepHeads.Path n (n.afterRow w.call.strand store evs) := (StepHeads.Path.refl n).row invₙ invₙ res w.call.strand
  have parts := way.events last
  have first : WordHeld w p i T m := by
    refine ⟨h.under, stands, storage, fun y there k d ws q u mode => ?_⟩
    obtain ⟨_, _, running, _⟩ := h.running
    obtain rfl := Option.some.inj (running.2.2.1.symm.trans there)
    rw [running.2.2.2.2.1] at mode
    cases mode
  rcases first.steps (begun_binders h checked) old nc word notLen h.reached.2.2.1 path reach run.2.1 with
    ⟨e, he, more⟩ | ⟨⟨_, _, held⟩, same⟩
  · exact .inl ⟨e, by rw [parts]; exact List.mem_append_left _ he, more⟩
  have history := allAgree_of_agreeing returnAgrees R.run n reach
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  obtain ⟨fn, j, b, node, i', left, here⟩ := SharesKept.at_of reach run res
  let d : RowDone C P Ty := SharesKept.contextOf reach history run stack res here
  rcases row_word d (held.top reach run.2.2.1) word notLen with ⟨x, ne, over⟩ | kept
  · refine .inl ?_
    have mem : x.access ∈ RowEvent.accesses evs := RowKept.access_mem (d := d.toRowContext.toInput) x
    obtain ⟨ev, hev, is⟩ := List.mem_filterMap.mp mem
    have grows := RowKept.trace_after n (ExitHistory.recording reach) w.call.strand store evs
    unfold Creation.appendEvents at grows
    have events : stepEvents n (n.afterRow w.call.strand store evs) =
        (evs.map RowEvent.toEvKind).map fun k => (⟨w.call.strand, k, n.originOf w.call.strand, false⟩ : Event) :=
      StepCounts.stepEvents_append (by rw [grows]; simp)
    refine ⟨⟨w.call.strand, ev.toEvKind, n.originOf w.call.strand, false⟩, ?_, x.access, ?_, ?_, over⟩
    · rw [parts, events]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨ev, hev, rfl⟩, rfl⟩)
    · cases ev with
      | access y u =>
        cases is
        rfl
      | refBind => cases is
    · cases hk : x.access.kind with
      | read => exact (ne hk).elim
      | write => simp [Access.writes, hk]
      | consume => simp [Access.writes, hk]
  · exact .inr (kept.trans same)

end Kernel.WaysKept
