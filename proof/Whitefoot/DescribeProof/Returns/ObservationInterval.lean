module

public import Whitefoot.OwnProofs.HostWaits
public import Whitefoot.DescribeProof.Returns.ObservationWindow
public import Whitefoot.OwnProofs.HostSites
public import Whitefoot.OwnProofs.ReturnPlaces
public import Whitefoot.DescribeProof.Returns.ObservationSubtree
public import Whitefoot.OwnProofs.CallKeeps
public import Whitefoot.OwnProofs.UpdateReturn

/-! # A descriptor during a call above its declaring frames

The tracked root predates the activation. Every write that could
replace the window would have to be under one of its fixed selections.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open CallWrites

variable {C P T : Type} [Code C P] [DecidableEq T] {R : SeqRun C P T}
  {w : Ongoing R} {c p : Place} {b u : T} {j : Nat} {s t : Store}

/-- A window address is interpreted with the root types of the
waiting frames. The auxiliary location needs no holder. -/
structure SupportWindow (w : Ongoing R) (c : Place) (j : Nat) (b : T) : Prop where
  old : w.Old c.root
  off : ∀ q, w.chosen q → q.covers c = false
  elem : ∃ u, R.tc.elem b = some u
  slot : j ≠ Layout.slots
  len : j ≠ Layout.len

omit [Code C P] [DecidableEq T] in
/-- Use the activation's own writes, selected once at entry. The
foreign selection may meet a descendant of the auxiliary word. -/
theorem SupportWindow.of_entries {e f : RowEntry} {q : Place} {i : Nat}
    (chosen : ∀ y, w.chosen y → y ∈ writeEntryPlaces s w.body w.call.act)
    (apart : ParameterWritesApart s w.body w.call.act)
    (read : e ∈ w.body.row) (measured : UnderEntry s w.call.act e (c.below [i]))
    (write : f ∈ w.body.row) (other : e.path.param ≠ f.path.param)
    (foreign : UnderEntry s w.call.act f q) (hit : q.overlaps (c.below [j]) = true)
    (old : w.Old c.root) (elem : R.tc.elem b = some u) (slot : j ≠ Layout.slots)
    (len : j ≠ Layout.len) : SupportWindow w c j b := by
  refine ⟨old, ?_, ⟨u, elem⟩, slot, len⟩
  intro y selected
  obtain ⟨g, member, places⟩ := List.mem_flatMap.mp (chosen y selected)
  by_cases writes : g.cat = .writes
  · simp only [writes, beq_self_eq_true, ↓reduceIte] at places
    exact parent_spared apart read measured write other foreign hit member writes ⟨y, places, ov_covers_refl y⟩
  · simp [writes] at places

omit [Code C P] [DecidableEq T] in
theorem SupportWindow.spared (h : SupportWindow w c j b) (allowed : w.Allowed p) : p.covers c = false := by
  refine Bool.eq_false_iff.mpr fun hit => ?_
  obtain ⟨q, selected, over⟩ := allowed (by rw [← (ov_covers_iff.mp hit).1]; exact h.old)
  exact Bool.false_ne_true ((h.off q selected).symm.trans (ov_covers_trans over hit))

omit [Code C P] [DecidableEq T] in
/-- Both addresses use the store immediately before the write. -/
theorem SupportWindow.put (h : SupportWindow w c j b) {v : Option Held} {rt : Root → Option T}
    (addr : RowEdit.addressTy R.tc s rt c = some b) (allowed : w.Allowed p)
    (typed : RowEdit.addressTy R.tc s rt p = some u) (put : s.put p v = some t) :
    RowEdit.addressTy R.tc t rt c = some b ∧ ownedAt t (c.below [j]) = ownedAt s (c.below [j]) := by
  obtain ⟨_, elem⟩ := h.elem
  have off := h.spared allowed
  have miss := typed_spares_support addr elem h.slot off typed
  refine ⟨(RowEdit.addressTy_put put (fun cover => by rw [off] at cover; cases cover)).trans addr, ?_⟩
  unfold ownedAt
  rw [FrameStep.get?_put_apart put miss]

theorem SupportWindow.row (d : RowDone C P T) {w : Ongoing d.R} (h : SupportWindow w c j b)
    (during : w.At d.m) (strand : d.strand = w.call.strand)
    {callers : List (Frame P)} (stack : d.st.frames = d.f :: callers)
    (addr : RowEdit.addressTy d.R.tc d.m.store (d.R.rootTy w.below d.m.store) c = some b) :
    RowEdit.addressTy d.R.tc d.store (d.R.rootTy w.below d.store) c = some b ∧
      ownedAt d.store (c.below [j]) = ownedAt d.m.store (c.below [j]) ∧
      RowEdit.addressTy d.R.tc d.store (RowKept.startTy d.toRowContext.toInput) c = some b ∧
      ∀ a ∈ RowEvent.accesses d.events, a.kind ≠ .read → a.place.overlaps (c.below [j]) = false := by
  have found : d.m.strand? w.call.strand = some d.st := by rw [← strand]; exact d.running.2.2.1
  obtain ⟨above, g, shape, act, point, _⟩ := during.parts found
  have low : w.below <:+ d.st.frames := by rw [shape]; exact ⟨above ++ [g], by simp⟩
  have mem := List.mem_of_find?_eq_some found
  have order := StackOrder.activationOrder d.reached mem
  rw [stack] at shape order
  obtain ⟨later, _, age, _⟩ := front_order shape order
  have outside : RowEdits.Outside d c.root := by
    have old := h.old
    constructor
    · intro y root
      rw [root] at old
      exact Nat.not_lt_of_le (by rw [← act]; exact age) old.2
    · intro o root
      rw [root] at old
      exact old
    · intro y binder o ks bound root
      rw [root] at old
      obtain ⟨_, x, hx, opened⟩ := old
      exact OpenBelow.callers_closed d.reached d.running stack d.point d.body binder
        ⟨_, [⟨.state o, []⟩], bound, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ x (later x hx) opened
  have off : ∀ y, RowEdits.Entry d y → (∀ n, y.root ≠ .constant n) → y.covers c = false := by
    rintro y ⟨e, he, writes, q, selected, over⟩ _
    exact h.spared (origin_allowed d w stack ⟨shape, act, point⟩ during.body during.live.1
      (.entry e he writes q selected over))
  obtain ⟨_, root⟩ := RowHeldFit.root_typed addr
  have types := root.trans (WaitingKept.root_suffix d.reached mem low root).symm
  have full : RowEdit.addressTy d.R.tc d.m.store (RowKept.startTy d.toRowContext.toInput) c = some b :=
    (RowOperands.addressTy_congr rfl types).symm.trans addr
  obtain ⟨_, elem⟩ := h.elem
  obtain ⟨next, kept, accesses⟩ := support_row d outside off full elem h.slot h.len
  rw [UpdateReturn.row_types stack later]
  refine ⟨(RowOperands.addressTy_congr rfl types).trans next, kept, next, ?_⟩
  intro a mem
  obtain ⟨x, rfl⟩ := SelectionKept.access_of d.toRowRun mem
  exact accesses x

/-- A write event on the old root that meets the auxiliary location
must name a host destination. Saved results have typed addresses
in the stack below the returning frame. -/
theorem SupportWindow.control {m n : Machine P} {e : Event} {a : Access}
    (h : SupportWindow w c j b) (during : w.At m) (reach : R.Reached m)
    (live : m.ended = none) (history : R.AgreedRun m)
    (addr : RowEdit.addressTy R.tc m.store (R.rootTy w.below m.store) c = some b)
    (fixed : ∀ x, c.root ≠ .constant x)
    (leaves : w.Leaves m n e) (kind : e.kind = .access a) (write : a.kind ≠ .read)
    (hit : a.place.overlaps (c.below [j]) = true) :
    w.HostNames m a.place := by
  have same : a.place.root = c.root := by
    by_cases eq : a.place.root = c.root
    · exact eq
    have miss : a.place.overlaps (c.below [j]) = false := ov_overlaps_of_root eq
    exact (Bool.false_ne_true (miss.symm.trans hit)).elim
  rcases leaves.source with apart | ⟨st, f, callers, store, evs, ctl, ev, calm, found, pending, mode, stack, res, mem, made⟩ |
    ⟨st, k, above, g, d, found, stack, hd, made⟩ | ⟨q, host, made⟩
  · exact (apart.2.1 a kind write (.inl (by rw [same]; exact h.old))).elim
  · have access : a ∈ RowEvent.accesses evs := by
      rw [kind] at made
      cases ev with
      | access x u =>
        cases made
        exact List.mem_filterMap.mpr ⟨_, mem, rfl⟩
      | refBind => cases made
    have run : R.Running m w.call.strand st f :=
      ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, calm⟩, live, found, pending, mode, callers, stack⟩
    obtain ⟨fn, j', body, node, i, out, here⟩ := SharesKept.at_of reach run res
    let d : RowDone C P T := SharesKept.contextOf reach history run stack res here
    have miss := (SupportWindow.row d h during rfl stack addr).2.2.2 a access write
    exact (Bool.false_ne_true (miss.symm.trans hit)).elim
  · rw [kind] at made
    cases made
    have all := history.agree.2 live _ _ found
    rw [stack] at all
    change d.root = c.root at same
    have nc : ∀ x, d.root ≠ .constant x := by rw [same]; exact fixed
    have low : w.below <:+ st.frames := by rw [stack]; exact ⟨k :: above ++ [g], by simp⟩
    have tail : (above ++ g :: w.below) <:+ st.frames := by rw [stack]; exact List.suffix_cons _ _
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨_, root⟩ := RowHeldFit.root_typed addr
    have full := WaitingKept.root_suffix reach mem low root
    have ready : ∃ t, pendingPosition R.tc m.store (R.rootTy (above ++ g :: w.below) m.store) t d = true := by
      cases above with
      | nil =>
        obtain ⟨_, _, _, t, _, _, _, pos⟩ := OpenStates.pending_of_suspended (g :: w.below)
          st.awaited k all.2 [] k g w.below rfl d hd
        exact ⟨t, pos⟩
      | cons f fs =>
        obtain ⟨_, _, _, t, _, _, _, pos⟩ := OpenStates.pending_of_suspended (f :: (fs ++ g :: w.below))
          st.awaited k all.2 [] k f (fs ++ g :: w.below) rfl d hd
        exact ⟨t, pos⟩
    obtain ⟨_, position⟩ := ready
    have there := (Bool.and_eq_true_iff.mp position).1
    have dest := CallFill.address_of_typed nc (RowEdit.typedAt_some nc (pending_unfrozen position) there) there
    obtain ⟨_, decl⟩ := RowHeldFit.root_typed dest
    have both := WaitingKept.root_suffix reach mem tail decl
    rw [same] at decl both
    have types := (decl.trans (both.symm.trans full)).trans root.symm
    obtain ⟨_, elem⟩ := h.elem
    obtain ⟨q, selected, over, _⟩ := leaves.spares.changes _ kind write (by change w.Old d.root; rw [same]; exact h.old)
    have off := h.spared (p := d) (fun _ => ⟨q, selected, over⟩)
    have window : RowEdit.addressTy R.tc m.store (R.rootTy (above ++ g :: w.below) m.store) c = some b :=
      (RowOperands.addressTy_congr rfl types).trans addr
    have miss := typed_spares_support window elem h.slot off dest
    exact (Bool.false_ne_true (miss.symm.trans hit)).elim
  · rw [kind] at made
    cases made
    exact host

omit [Code C P] in
/-- A result written after the returning frame has been removed. -/
theorem SupportWindow.result (h : SupportWindow w c j b) {rt : Root → Option T} {tr tr' : History} {v : Owned}
    (addr : RowEdit.addressTy R.tc s rt c = some b) (allowed : w.Allowed p)
    (write : UpdateReturn.Write R.tc rt s t tr tr' p u v) :
    RowEdit.addressTy R.tc t rt c = some b ∧ ownedAt t (c.below [j]) = ownedAt s (c.below [j]) :=
  h.put addr allowed write.address write.put

omit [Code C P] [DecidableEq T] in
/-- Once all destinations have been compared in the same store,
each subsequent write preserves the address of the window. -/
private theorem pairs_spare {rt : Root → Option T} {tc : TypeCells T} {x : StrandId} {hs : List ObjId}
    {z : Place} : ∀ (xs : List (Place × Held)) {m n : Machine P}, writePairs m x hs xs = .ok n →
      (∀ y ∈ xs, y.1.covers z = false) →
      RowEdit.addressTy tc m.store rt z = some b →
      RowEdit.addressTy tc n.store rt z = some b
  | [], m, n, ok, _, addr => by
    simp only [writePairs] at ok
    cases ok
    exact addr
  | (q, v) :: xs, m, n, ok, miss, addr => by
    simp only [writePairs] at ok
    split at ok
    · rename_i mid first
      have off := miss (q, v) List.mem_cons_self
      exact pairs_spare xs ok (fun y hy => miss y (List.mem_cons_of_mem _ hy))
        ((RowEdit.addressTy_put (StoreSame.lifecycleWrite_put first)
          (fun hit => (Bool.false_ne_true (off.symm.trans hit)).elim)).trans addr)
    · cases ok

omit [Code C P] in
private theorem ready_place {F : HostWrites.Frames P T} {dest : Place} {writes : List Place}
    {gives : List Held} {outcome : Held}
    (ready : HostSites.Ready R F s dest writes gives outcome) (mem : p ∈ dest :: writes) :
    ∃ ty, HostWrites.Lands R F s p ty := by
  obtain ⟨_, _, _, _, last, ps, targets, _, each, _⟩ := ready.last
  rcases List.mem_cons.mp mem with rfl | mem
  · exact ⟨_, last⟩
  rw [targets] at mem
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
  exact ⟨_, each y hy⟩

omit [Code C P] in
/-- A place the host writes has the address its type gives. -/
private theorem landed_address {F : HostWrites.Frames P T} {ty : T} (place : HostWrites.Lands R F s p ty) :
    RowEdit.addressTy R.tc s (R.rootTy F.all s) p = some ty :=
  have typed := (Bool.and_eq_true_iff.mp place.position).1
  CallFill.address_of_typed place.fixed
    (RowEdit.typedAt_some place.fixed (pending_unfrozen place.position) typed) typed

omit [Code C P] in
/-- The host names its targets together. Its readiness evidence
gives an address for each in that common store. -/
theorem SupportWindow.host (h : SupportWindow w c j b)
    {F : HostWrites.Frames P T} {dest : Place} {writes : List Place} {gives : List Held} {outcome : Held}
    {m n : Machine P} {x : StrandId} {hs : List ObjId} {xs : List (Place × Held)}
    (ready : HostSites.Ready R F m.store dest writes gives outcome)
    (allowed : ∀ q ∈ dest :: writes, w.Allowed q)
    (addr : RowEdit.addressTy R.tc m.store (R.rootTy F.all m.store) c = some b)
    (names : ∀ y ∈ xs, y.1 ∈ dest :: writes)
    (ok : writePairs m x hs xs = .ok n) :
    RowEdit.addressTy R.tc n.store (R.rootTy F.all m.store) c = some b ∧
      ownedAt n.store (c.below [j]) = ownedAt m.store (c.below [j]) := by
  obtain ⟨_, elem⟩ := h.elem
  have miss : ∀ y ∈ xs, y.1.overlaps (c.below [j]) = false := by
    intro y hy
    obtain ⟨_, place⟩ := ready_place ready (names y hy)
    exact typed_spares_support addr elem h.slot (h.spared (allowed _ (names y hy)))
      (landed_address place)
  have clear : ∀ y ∈ xs, y.1.covers c = false := fun y hy => h.spared (allowed _ (names y hy))
  refine ⟨pairs_spare xs ok clear addr, ?_⟩
  unfold ownedAt
  rw [ReturnPlaces.writePairs_get xs ok miss]

/-- Compare a host destination at row exit for an immediate call, or
in the waiting store for production and resumption. -/
theorem SupportWindow.host_apart {m : Machine P}
    (h : SupportWindow w c j b) (during : w.At m) (reach : R.Reached m)
    (live : m.ended = none) (history : R.AgreedRun m)
    (addr : RowEdit.addressTy R.tc m.store (R.rootTy w.below m.store) c = some b)
    (off : p.covers c = false) (host : w.HostNames m p) :
    p.overlaps (c.below [j]) = false := by
  obtain ⟨_, elem⟩ := h.elem
  obtain ⟨st, found, called | waiting⟩ := host
  · obtain ⟨f, callers, store, evs, name, args, waits, dest, ws, next, calm, pending, mode, stack, res, hp⟩ := called
    have run : R.Running m w.call.strand st f :=
      ⟨⟨reach.2.2.1, reach.2.2.1.busy_row res, calm⟩, live, found, pending, mode, callers, stack⟩
    obtain ⟨fn, j', body, node, i, out, here⟩ := SharesKept.at_of reach run res
    let d : RowDone C P T := SharesKept.contextOf reach history run stack res here
    obtain ⟨call⟩ := HostPlaces.host_call d (name := name) (args := args) (waits := waits)
      (dest := dest) (writes := ws) (n := next) rfl
    have below := (SharesKept.agrees_top history.agree run stack here.point here.body here.state).2
    have window := (SupportWindow.row d h during rfl stack addr).2.2.1
    rw [← HostSites.all_types stack call] at window
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨_, _, place⟩ := HostSites.lands_dest stack below call
      exact typed_spares_support window elem h.slot off
        (landed_address place)
    · rw [call.written] at hp
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, _, _, _, _, address⟩ := call.address hy
      change RowEdit.addressTy R.tc store (R.rootTy st.frames store) y.1 = _ at address
      rw [stack] at address
      exact typed_spares_support window elem h.slot off address
  · obtain ⟨k, dest, ws, next, v, mode, hp, stage⟩ := waiting
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨f, callers, body, state, stands, _⟩ := HostSites.stands_waiting reach history live mem mode
    obtain ⟨last, ready⟩ := HostSites.awaits_waiting reach history mem mode f callers body state stands
    have lands : ∃ ty, HostWrites.Lands R (HostSites.framesAt R m st f callers body state) m.store p ty := by
      rcases stage with fresh | rfl
      · exact ready_place (ready fresh) hp
      obtain ⟨_, _, _, _, place⟩ := last
      exact ⟨_, place⟩
    obtain ⟨_, place⟩ := lands
    obtain ⟨above, g, shape, _⟩ := during.parts found
    have low : w.below <:+ st.frames := by rw [shape]; exact ⟨above ++ [g], by simp⟩
    obtain ⟨_, root⟩ := RowHeldFit.root_typed addr
    have full := WaitingKept.root_suffix reach mem low root
    rw [stands.frames] at full
    have window : RowEdit.addressTy R.tc m.store (R.rootTy (f :: callers) m.store) c = some b :=
      (RowOperands.addressTy_congr rfl (full.trans root.symm)).trans addr
    exact typed_spares_support window elem h.slot off
      (landed_address place)

/-- Every non-read event of a step above the activation misses the
entire support subtree. -/
theorem SupportWindow.event {m n : Machine P} {e : Event} {a : Access}
    (h : SupportWindow w c j b) (during : w.At m) (reach : R.Reached m)
    (live : m.ended = none) (history : R.AgreedRun m)
    (addr : RowEdit.addressTy R.tc m.store (R.rootTy w.below m.store) c = some b)
    (fixed : ∀ x, c.root ≠ .constant x)
    (leaves : w.Leaves m n e) (kind : e.kind = .access a) (write : a.kind ≠ .read) :
    a.place.overlaps (c.below [j]) = false := by
  refine Bool.eq_false_iff.mpr fun hit => ?_
  have host := h.control during reach live history addr fixed leaves kind write hit
  have off := h.spared (p := a.place) fun old => by
    obtain ⟨q, selected, over, _⟩ := leaves.spares.changes a kind write old
    exact ⟨q, selected, over⟩
  exact Bool.false_ne_true ((h.host_apart during reach live history addr off host).symm.trans hit)

end Kernel.ReferentVersions
