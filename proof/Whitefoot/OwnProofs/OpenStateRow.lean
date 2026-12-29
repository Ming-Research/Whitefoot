import Whitefoot.OwnProofs.OpenStateShaped
import Whitefoot.OwnProofs.RowBoundary
import Whitefoot.OwnProofs.RowControl
import Whitefoot.OwnProofs.CallAccess

/-!
# Shared state at the boundary of a realized row

The row starts with the fit carried by the incoming step. Its own
`StatesFitAt.openFit` is unavailable while checking what the row leaves.
-/

namespace Kernel.OpenStateRow

open SeqRun
open Hold

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Every saved statement binding of the running frame names a whole state
of its declared type on entry, including the bindings beside the target. -/
theorem entry (d : RowWhole C P Ty) (fit : d.R.OpenFit d.m)
    (types : StatementBindings.BindersTyped d.R d.m) {x : String}
    (hx : x ∈ d.b.openBinders d.j) :
    ∃ t o, d.b.decl? x = some (t, .ref) ∧
      boundState d.m.store d.f.act x = some ⟨.state o, []⟩ ∧
      holdsFitExcept d.R.tc d.m.store t ⟨.state o, []⟩ [] = true := by
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have head : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
  obtain ⟨y, label, member⟩ := OpenStateRootTyped.label_of_opened hx
  have binder := Body.statementBinders_atomic
    (BinderSet.label_binder d.j (Pr.label_lt label) y label) member
  have held := (hold_inv d.runs).sh d.st mem
  rw [stack] at held
  obtain ⟨o, ho, saved⟩ := (OpenStates.holding_split [] held d.point d.body label).1.each x member
  have opened : d.R.OpenIn d.f d.b y :=
    ⟨d.fn, d.j, d.point, d.body, StateLanding.atomic_of_binder binder, label⟩
  have atHead := (fit d.st mem).1
  rw [Strand.awaited_run d.running.2.2.2.2.1] at atHead
  obtain ⟨t, named, whole⟩ := atHead [] d.f callers stack ⟨d.b, y, opened⟩ o ho
  have binding : StatementBindings.BinderNames d.R d.m o (d.b.decl? x) :=
    ⟨d.f, d.b, x, ⟨d.st, mem, head, d.fn, d.j, d.point, d.body, binder⟩, ⟨[], saved⟩, rfl⟩
  exact ⟨t, o, types.agree o _ _ binding named.names, by simp [boundState, saved], whole⟩

/-- The binding types on arrival need the facts at the source of the
incoming step. The destination's row supplies no binding type here. -/
theorem bindingTypes {R : SeqRun C P Ty} {m : Machine P} (here : R.At m)
    (past : ∀ u, R.StrictlyBefore m u → R.Reached u) :
    StatementBindings.BindersTyped R m := by
  rcases here.last with rfl | ⟨u, src, earlier, step⟩
  · exact StatementBindings.typed_start
  · have reached := past u ⟨earlier, m, src, step, .refl _⟩
    exact StatementBindings.typed_step reached (StatementBindings.bindersTyped_reached reached) step

/-- The stack lookup for an open state agrees with the saved declaration,
even when an earlier binding in the search names the same object. -/
theorem rootType (d : RowWhole C P Ty) (types : StatementBindings.BindersTyped d.R d.m)
    {x : String} {t : Ty} {o : ObjId} (hx : x ∈ d.b.openBinders d.j)
    (decl : d.b.decl? x = some (t, .ref))
    (bound : boundState d.m.store d.f.act x = some ⟨.state o, []⟩) :
    d.R.rootTy d.st.frames d.m.store (.state o) = some t := by
  obtain ⟨y, label, member⟩ := OpenStateRootTyped.label_of_opened hx
  have binder := Body.statementBinders_atomic
    (BinderSet.label_binder d.j (Pr.label_lt label) y label) member
  obtain ⟨_, _, saved⟩ := OpenStateRootTyped.boundState_eq bound
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  have head := RowShares.frame_mem d.toRowRun
  have named : StatementBindings.BinderNames d.R d.m o (some (t, .ref)) :=
    ⟨d.f, d.b, x, ⟨d.st, mem, head, d.fn, d.j, d.point, d.body, binder⟩, ⟨[], saved⟩, decl⟩
  cases lookup : d.R.rootTy d.st.frames d.m.store (.state o) with
  | some u =>
    have found := WaitingKept.named_binder (R := d.R) mem (fun _ h => h) lookup
    exact congrArg some (Prod.mk.inj (Option.some.inj (types.agree o _ _ found named))).1
  | none =>
    exfalso
    simp only [SeqRun.rootTy, stackRootTy] at lookup
    have gives := List.findSome?_eq_none_iff.mp lookup d.f head
    simp only [d.point, d.body, Option.bind_some] at gives
    cases found : d.b.atomicBinders.find?
        (fun name => d.m.store.root? (.binding d.f.act name) == some (.ref ⟨.state o, []⟩)) with
    | none =>
      have off := List.find?_eq_none.mp found x binder
      simp [saved] at off
    | some z =>
      have savedZ : d.m.store.root? (.binding d.f.act z) = some (.ref ⟨.state o, []⟩) := by
        simpa using List.find?_some found
      have namedZ : StatementBindings.BinderNames d.R d.m o (d.b.decl? z) :=
        ⟨d.f, d.b, z, ⟨d.st, mem, head, d.fn, d.j, d.point, d.body, List.mem_of_find?_eq_some found⟩,
          ⟨[], savedZ⟩, rfl⟩
      simp [found, types.agree o _ _ namedZ named] at gives

/-- The address checks at an access use the same root types as the row
entry while a statement is open. -/
theorem accessRootTypes (d : RowRun C P Ty) (noBegin : d.node.beginsAtomic = false)
    (x : RowAccess d) : d.R.rootTy d.st.frames x.before = d.R.rootTy d.st.frames d.m.store :=
  d.prefix_invariant (Q := fun u => d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames d.m.store) rfl
    (fun y old => (RowShares.access_types_run d noBegin y).trans old) _
    (Nat.le_of_lt (RowFormedStep.access_index d x)) x.path rfl

/-- An actual handback has a statement open on entry. -/
private theorem handback_label (d : RowWhole C P Ty) {next : P} (ends : d.ctl = .atomicEnd next) :
    ∃ x, d.b.openBinder d.j = some x ∧ d.node.evs.getLast? = some (.atomicEnd x) := by
  obtain ⟨fn, j, b, node, row⟩ := row_facts d.runs d.running d.ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (d.point.symm.trans row.point))
  obtain rfl := Option.some.inj (d.body.symm.trans row.body)
  obtain rfl := Option.some.inj (d.atNode.symm.trans row.hn)
  have edge := row.edge
  rw [ends] at edge
  obtain ⟨⟨k, _, successor⟩, x, last⟩ := edge
  have atomic := hasAtomic_of_end d.atNode last
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  obtain ⟨callers, stack⟩ := d.running.2.2.2.2.2
  have held := (hold_inv d.runs).sh d.st mem
  rw [stack] at held
  obtain ⟨label, hl⟩ := label_of_sh held d.point d.body atomic
  have open_ := (end_labels row.closed row.edges atomic d.atNode hl row.steps last successor).1
  rw [open_] at hl
  exact ⟨x, congrArg Option.join hl, last⟩

/-- Atomic handback has no accesses of its own and leaves every saved state
binding's content whole. The incoming fit supplies all of that content. -/
theorem handback (d : RowWhole C P Ty) (fit : d.R.OpenFit d.m)
    (types : StatementBindings.BindersTyped d.R d.m) {next : P} (ends : d.ctl = .atomicEnd next) :
    openStateFit d.context d.m.store d.store d.f.act d.node d.ctl = true := by
  obtain ⟨x, opened, last⟩ := handback_label d ends
  have only : d.node.evs = [.atomicEnd x] := StateLanding.alone d (Ev.mem_of_getLast? last) rfl
  have count := d.access_count
  rw [only] at count
  have quiet : RowEvent.accesses d.events = [] := List.length_eq_zero_iff.mp count
  have same := (RowControl.silent_row d.result quiet).1
  unfold openStateFit
  simp only [RowRun.context, ctxAt, opened, last, ends]
  apply List.all_eq_true.mpr
  intro y hy
  have mem : y ∈ d.b.openBinders d.j := by simpa only [Body.openBinders, opened] using hy
  obtain ⟨t, o, decl, bound, whole⟩ := entry d fit types mem
  simpa only [decl, bound, same] using whole

/-- An access outside a state root, or a read of that root, preserves its
contents through the actual row, including its last access. -/
theorem unchanged (d : RowRun C P Ty) (o : ObjId)
    (outside : ∀ x : RowAccess d, x.access.kind ≠ .read → x.access.place.root ≠ .state o) :
    d.store.root? (.state o) = d.m.store.root? (.state o) :=
  d.boundary_invariant (Q := fun u => u.root? (.state o) = d.m.store.root? (.state o)) rfl
    (fun x old => (RowOperands.advance_root x.advance _ (outside x)).trans old) d.finalBoundary

/-- The result check of an end take relates its actual length write to
the length its own read found. -/
private theorem pop_length (d : RowRun C P Ty) {pre post : List (Ev Ty)} {p : RPlace Ty}
    {dest : String} {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ .pop p dest :: post) (k : d.TakeAccesses pre p dest s prior)
    (start : k.start = (d.captures pre).accesses +
      (resolveAccesses d.widths d.context (d.captures pre).input p).length) :
    (Written.value (heldPred (s.get? k.len.access.place)) : Written Ty).leaves
      d.R.tc (k.shorten.after.get? k.shorten.access.place) = true := by
  let input := (d.captures pre).input
  let reads := resolveAccesses d.widths d.context input p
  let locs := resolve input p
  let n := (d.captures pre).accesses
  let writes : List (SAccess Ty) :=
    [wordRead locs p Layout.len, wordRead locs p Layout.head, wordRead locs p Layout.cap,
      ⟨.consume, locs.map (·.extend [.part k.windowTy .last]), false, some (p.extend [.part k.windowTy .last]), none⟩,
      ⟨.write, locs.map (·.extend [.measure Layout.len]), false, some (p.extend [.measure Layout.len]), none⟩,
      ⟨.write, [bindingLoc dest], false, none, none⟩]
  have type : d.context.body.placeTy d.context.tc p = some k.windowTy := k.type
  have accesses : evAccesses d.widths d.context input (d.captures pre).index (.pop p dest) =
      reads ++ writes := by
    simp only [evAccesses, type, Option.map_some] <;> rfl
  have len : n + (evAccesses d.widths d.context input (d.captures pre).index (.pop p dest)).length - 6 =
      k.start := by
    rw [accesses]
    change k.start = n + reads.length at start
    simp only [writes, List.length_append, List.length_cons, List.length_nil]
    omega
  have slot : n + (evAccesses d.widths d.context input (d.captures pre).index (.pop p dest)).length - 3 =
      k.start + 3 := by
    rw [accesses]
    change k.start = n + reads.length at start
    simp only [writes, List.length_append, List.length_cons, List.length_nil]
    omega
  have held := (d.event_writes events).2
  change writesHeld d.R.tc d.snapshot (RowEvent.accesses d.events) n
    (evAccesses d.widths d.context input (d.captures pre).index (.pop p dest)) _ = true at held
  simp only [evWrites] at held
  rw [len, slot, accesses] at held
  rw [RowWrites.held_skip (RowOwners.noWrites_resolve _ _ _)] at held
  change k.start = n + reads.length at start
  rw [← start] at held
  have result : (Written.value (heldPred (foundAt d.snapshot (RowEvent.accesses d.events) k.start)) :
      Written Ty).leaves d.R.tc (leftAt d.snapshot (RowEvent.accesses d.events) (k.start + 4)) = true := by
    change ((Written.value (heldPred (foundAt d.snapshot (RowEvent.accesses d.events) k.start)) :
      Written Ty).leaves d.R.tc (leftAt d.snapshot (RowEvent.accesses d.events) (k.start + 4)) && _) = true at held
    exact (Bool.and_eq_true_iff.mp held).1
  rw [← k.shortenIndex, k.shorten.left, ← k.lenIndex, k.len.found, k.lenStore] at result
  exact result

/-- For a pop of a window inside an open state, the actual slot consumption
and length write together preserve exact fit of the state. -/
theorem pop_pair (d : RowRun C P Ty) {pre post : List (Ev Ty)} {p : RPlace Ty}
    {dest : String} {s : Store} {prior : List RowEvent}
    (events : d.node.evs = pre ++ .pop p dest :: post) (k : d.TakeAccesses pre p dest s prior)
    (start : k.start = (d.captures pre).accesses +
      (resolveAccesses d.widths d.context (d.captures pre).input p).length)
    (lenPlace : k.len.access.place = k.window.below [Layout.len])
    {o : ObjId} {t : Ty}
    (above : (⟨.state o, []⟩ : Place).covers k.window = true)
    (root : d.R.rootTy d.st.frames s (.state o) = some t)
    (fit : holdsFitExcept d.R.tc s t ⟨.state o, []⟩ [] = true) :
    holdsFitExcept d.R.tc k.shorten.after t ⟨.state o, []⟩ [] = true := by
  obtain ⟨_, _, _, fresh, _⟩ := k.takeOperand (p.extend [.part k.windowTy .last]) rfl
  rw [k.takeStore, k.takeRefs] at fresh
  obtain ⟨last, selected, member⟩ := k.slot
  obtain ⟨storage, n, h, c, desc, pos, slotPlace⟩ := RowShape.part_slot fresh k.resolves selected member
  have law : LawfulCells d.R.tc := d.runs.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have address : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) ⟨.state o, []⟩ = some t := by
    simp [RowEdit.addressTy, RowEdit.route, root]
  have typed := (callsTyped_at d.runs.1.2.2.2.1 d.body (List.mem_of_getElem? d.atWhole)
    (d.mem_whole (show .pop p dest ∈ d.node.evs by rw [events]; simp))).1
  simp only [evTyped, k.type, Bool.and_eq_true] at typed
  have window := RowShape.part_window k.type typed.1
  have word : ∃ b sg x, s.get? (k.window.below [Layout.len]) = some (.owned (.int b sg x)) := by
    have present : (wordAt s k.window Layout.len).isSome = true := by
      cases eq : wordAt s k.window Layout.len with
      | none => simp [descriptor, eq] at desc
      | some _ => rfl
    unfold wordAt at present
    split at present
    · exact ⟨_, _, _, ‹_›⟩
    · cases present
  obtain ⟨b, sg, x, word⟩ := word
  obtain ⟨v, own⟩ := EntriesTyped.get_owned_of_below (by simp) word
  obtain ⟨m, shape⟩ := FitEdit.fit_down law fit address (RowEdit.storage_facts storage).1 above own
  have take := (RowShape.advance_consume k.take.advance k.takeKind).1
  rw [k.takeStore, slotPlace] at take
  have index : (RowEvent.accesses k.take.prior).length + 1 = (RowEvent.accesses k.shorten.prior).length := by
    rw [k.takeIndex, k.shortenIndex]
  have middle : k.shorten.before = k.take.after := by
    have snap := k.take.snapshot_after
    rw [index] at snap
    exact Option.some.inj ((k.shorten.path.storeBefore (point := d.f.point)).symm.trans snap)
  have written := pop_length d events k start
  rw [lenPlace, word, k.shortenPlace] at written
  have left : k.shorten.after.get? (k.window.below [Layout.len]) =
      some (.owned (.int b sg (x - 1))) := by
    simpa [heldPred, Written.leaves] using written
  have shorten : k.take.after.put (k.window.below [Layout.len]) (some (.owned (.int b sg (x - 1)))) =
      some k.shorten.after := by
    have step := RowShape.advance_write k.shorten.advance k.shortenKind (by rw [k.shortenPlace]; exact left)
    rw [middle, k.shortenPlace] at step
    rcases step with put | same
    · exact put
    · exfalso
      have apart := FitEdit.word_apart
        (ov_covers_refl (k.window.below [Layout.slots, (d.R.tc.subscript k.windowTy).slot h c (n - 1)]))
        (show Layout.len ≠ Layout.slots by decide)
      rw [same, StateProof.get?_put_apart take apart, word] at left
      simp only [Option.some.injEq, Held.owned.injEq, Owned.int.injEq, true_and] at left
      omega
  exact (FitEdit.take_fit law take shorten word desc pos storage window ⟨m, v, own, shape⟩ fit address
    (fun cover => (FitEdit.same_of_cover cover (Nat.zero_le _)).symm)).1

/-- A consuming update clears the actual control destination at the
marked access. Its address's type is checked in the store of the take. -/
theorem update_take (d : RowRun C P Ty) {pre : List (Ev Ty)} {p : RPlace Ty} {fn : Nat}
    {args : List (Arg Ty)} {ws : List (RPlace Ty)} {s : Store} {prior : List RowEvent}
    (last : d.node.evs = pre ++ [.update p fn args ws]) (cut : d.boundary pre s prior)
    (consumes : targetConsumed d.context p = true) :
    ∃ x : RowAccess d, x.before = s ∧ d.ctl.pendingDest = [x.access.place] ∧
      s.put x.access.place none = some x.after ∧
      ∃ t, d.b.placeTy d.R.tc p = some t ∧
        RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) x.access.place = some t := by
  obtain ⟨x, _, _, before, _, facts⟩ := CallAccess.targetAt (r := d) last cut
  obtain ⟨_, matched, _, operand⟩ := facts
  obtain ⟨kind, mark⟩ := matched_kind matched
  simp only [CallAccess.targetAccess, consumes, ↓reduceIte] at kind mark
  have dest : d.ctl.pendingDest = [x.access.place] := by
    simp only [accessMatches, Bool.and_eq_true, mark, Bool.not_true, Bool.false_or, beq_iff_eq] at matched
    exact matched.1.2
  have take := (RowShape.advance_consume x.advance kind).1
  obtain ⟨_, _, _, _, checked⟩ := operand p rfl
  obtain ⟨t, ty, addr⟩ := RowEditClass.typed_address checked (by rw [kind]; decide)
    (by intro write; rw [kind] at write; cases write)
  rw [before] at take addr
  exact ⟨x, before, dest, take, t, ty, addr⟩

/-- The event proof works at the state root. A missing part requires the
marked take of a consuming update at the end of this node. -/
def Leaves (d : RowRun C P Ty) (t : Ty) (o : ObjId) : Prop :=
  holdsFitExcept d.R.tc d.store t ⟨.state o, []⟩ [] = true ∨
  ∃ p fn args ws, d.node.evs.getLast? = some (.update p fn args ws) ∧
    targetConsumed d.context p = true ∧
    holdsFitExcept d.R.tc d.store t ⟨.state o, []⟩ d.ctl.pendingDest = true

/-- Written arguments can move a local owner, never the open state.
The selected address follows the owner's path without a dereference. -/
private theorem argument_root (d : RowRun C P Ty) {pre : List (Ev Ty)} {e : Ev Ty}
    (last : d.node.evs = pre ++ [e]) {x : RowAccess d} {p : RPlace Ty}
    (member : Arg.own (.use p .move) ∈ CallAccess.callActuals e) (take : CallAccess.Taken x p) :
    ∃ y, x.access.place.root = .binding d.f.act y := by
  have operand : Leaf.use p .move ∈ e.operands := by
    cases e <;> simp [CallAccess.callActuals] at member
    all_goals exact List.mem_filterMap.mpr ⟨_, member, rfl⟩
  have clean := event_not_rejected d.runs.1.1 d.nodeAtRow pre e _ (d.whole_split last)
  rw [← (d.capturePositions pre).2.2.1] at clean
  have good := RowEdit.prefix_good (d := d) (pre := pre) ⟨[e], last.symm⟩
  have ok := Occupancy.moved_operands_ok d.context _ good.liveNodup e clean p operand
  rcases RowOperands.consume_none ok with ⟨y, owner⟩ | ⟨z, root⟩
  · obtain ⟨sel, fresh, placed⟩ := take.selected
    obtain ⟨_, _, nd⟩ := RowOperands.ownRoot_some owner
    obtain ⟨written, start⟩ := RowOperands.own_start owner
      (formationStore d.m.store x.before d.f.act p.root) d.f.act (boundSoFar d.f.act x.prior)
    have walk := (RowOperands.resolve_split _ d.context _ _ _ p).symm.trans (RowEdit.fresh_resolves fresh)
    rw [written, start] at walk
    exact ⟨y, RowOperands.under_places (RowOperands.fold_under (R := .binding d.f.act y)
      p.steps (.one (Place.binding d.f.act y)) sel rfl nd walk) placed⟩
  · exact absurd root (RowOperands.place_not_state d (by rw [last]; simp : e ∈ d.node.evs)
      (RowKeyEdits.operand_place operand) z)

/-- A marked take preserves fit outside its actual destination. At a
proper subplace the old value witnesses occupancy for the address type. -/
private theorem take_fit (d : RowRun C P Ty) {x : RowAccess d} {p : RPlace Ty}
    (take : CallAccess.Taken x p) {t : Ty} {o : ObjId}
    (root : d.R.rootTy d.st.frames x.before (.state o) = some t)
    (before : holdsFitExcept d.R.tc x.before t ⟨.state o, []⟩ [x.access.place] = true) :
    holdsFitExcept d.R.tc x.after t ⟨.state o, []⟩ [x.access.place] = true := by
  by_cases same : x.access.place.root = .state o
  · have edit : RowKept.Edit x.before x.after x.access.place := .inr ⟨none, take.put⟩
    refine edit.fit (fun c => by rw [same]; intro eq; cases eq)
      (fun _ => ⟨_, List.mem_singleton_self _, ov_covers_refl _, ?_⟩)
      (placeTyped_of_typed (OpenStates.typed_root root)) before
    rcases take.source (now := x.before) rfl with empty | ⟨w, u, get, addr⟩
    · have eq : x.access.place = ⟨.state o, []⟩ := by
        rw [← same, ← empty]
      rw [eq]
      exact ⟨t, OpenStates.typed_root root⟩
    · exact ⟨u, EntriesTyped.typed_of_address addr ⟨w, get⟩⟩
  · exact FitEdit.fit_of_same (RowOperands.get_congr (RowOperands.advance_root x.advance (.state o) (fun _ => same))) before

/-- Traverse the final call from its pre-event store. Only the marked
take can change the state. Its comparison identifies the destination,
and all subsequent argument accesses preserve the remaining contents. -/
theorem call_fit (d : RowRun C P Ty) (quiet : d.node.beginsAtomic = false)
    {pre : List (Ev Ty)} {e : Ev Ty} {fn : Nat} {ws : List (RPlace Ty)}
    (last : d.node.evs = pre ++ [e]) (callee : e.callee = some (fn, ws))
    {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior)
    {t : Ty} {o : ObjId} (root : d.R.rootTy d.st.frames d.m.store (.state o) = some t)
    (whole : holdsFitExcept d.R.tc s t ⟨.state o, []⟩ [] = true) : Leaves d t o := by
  let taken := ∃ p f args writes, e = .update p f args writes ∧ targetConsumed d.context p = true
  classical
  let holes := if taken then d.ctl.pendingDest else []
  have start : holdsFitExcept d.R.tc s t ⟨.state o, []⟩ holes = true :=
    holdsFit_mono (fun _ h => by cases h) whole
  have count := (d.position_of_boundary _ _ _ cut).2.1
  obtain ⟨_, _, _, path, _⟩ := cut
  obtain ⟨_, _, _, done, _⟩ := d.finalBoundary
  have le := RowShares.accesses_le d pre [e]
  rw [← last, (d.capturePositions d.node.evs).2.1, ← d.access_count, count] at le
  have final : holdsFitExcept d.R.tc d.store t ⟨.state o, []⟩ holes = true := by
    refine RowBoundary.segment d (Q := fun u _ => holdsFitExcept d.R.tc u t ⟨.state o, []⟩ holes = true)
      path start done ?_ le (Nat.le_refl _)
    intro x lo _ before
    rw [← count] at lo
    rcases CallAccess.classify (r := d) last callee x lo with same |
      ⟨_, _, pending, p, f, args, writes, eq, consumed, take⟩ | ⟨_, member, _, take⟩
    · rw [← same]
      exact before
    · have yes : taken := ⟨p, f, args, writes, eq, consumed⟩
      have only : holes = [x.access.place] := by simp only [holes, ite_eq_left yes, pending]
      rw [only] at before ⊢
      exact take_fit d take (by rw [accessRootTypes d quiet x]; exact root) before
    · obtain ⟨y, binding⟩ := argument_root d last member take
      exact FitEdit.fit_of_same (RowOperands.get_congr (RowOperands.advance_root x.advance (.state o)
        (fun _ => by rw [binding]; intro eq; cases eq))) before
  by_cases yes : taken
  · obtain ⟨p, f, args, writes, eq, consumed⟩ := id yes
    exact .inr ⟨p, f, args, writes, by simp [last, eq], consumed, by simpa only [holes, ite_eq_left yes] using final⟩
  · exact .inl (by simpa only [holes, ite_eq_right yes] using final)

/-- For the remaining events, a non-read access is a binding write,
a decision word, or a move from an own-mode operand. None changes a
statement state, even when an earlier event of the node did. -/
theorem other_final (d : RowRun C P Ty) {pre : List (Ev Ty)} {e : Ev Ty}
    (last : d.node.evs = pre ++ [e])
    (na : ∀ p src, e ≠ .assign p src) (nu : ∀ p f args ws, e ≠ .update p f args ws)
    (ns : ∀ p q, e ≠ .swap p q) (np : ∀ b x, e ≠ .pop b x)
    {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior) (o : ObjId) :
    d.store.root? (.state o) = s.root? (.state o) := by
  have clean := event_not_rejected d.runs.1.1 d.nodeAtRow pre e _ (d.whole_split last)
  rw [← (d.capturePositions pre).2.2.1] at clean
  have good := RowEdit.prefix_good (d := d) cut.1
  have count := (d.position_of_boundary _ _ _ cut).2.1
  obtain ⟨_, n, _, path, _⟩ := cut
  obtain ⟨_, _, _, done, _⟩ := d.finalBoundary
  have le := RowShares.accesses_le d pre [e]
  rw [← last, (d.capturePositions d.node.evs).2.1, ← d.access_count, count] at le
  refine RowBoundary.segment d (Q := fun u _ => u.root? (.state o) = s.root? (.state o))
    path rfl done ?_ le (Nat.le_refl _)
  intro x lo _ before
  refine (RowOperands.advance_root x.advance _ ?_).trans before
  intro nr state
  obtain ⟨pre', e', sa, pos⟩ := x.positions.1
  have matched := (x.positions.2 _ _ _ pos).2.1
  have nonread : sa.kind ≠ .read := fun rd => nr ((matched_kind matched).1.trans rd)
  have index := RowAccess.static_at pos
  rw [n] at lo
  rw [last, (d.capturePositions pre).2.2.2, nodeAccessesFrom, nodeAccessesFrom,
    List.append_nil, List.getElem?_append_right lo, (d.capturePositions pre).1] at index
  have mem := List.mem_of_getElem? index
  cases place : sa.place with
  | none =>
    have off : x.access.atWord = false := Access.off_word fun _ eq => by rw [state] at eq; cases eq
    obtain ⟨_, l, hl, concrete⟩ := RowOwners.match_loc matched (matched_off matched off)
    obtain ⟨y, rfl⟩ := RowKept.bound_event d.context _ pre.length e sa mem place nonread l hl
    rw [RowOperands.bindingLoc_place concrete] at state
    cases state
  | some p =>
    have moved := RowShares.moved_event d.context _ pre.length e na nu ns np sa mem nonread p place
    have ok := Occupancy.moved_operands_ok d.context _ good.liveNodup e clean p moved
    rcases RowOperands.consume_none ok with ⟨y, owner⟩ | ⟨z, root⟩
    · have locs := RowShares.placed_other d.context _ pre.length e na np sa mem nonread p place
      obtain ⟨binding, _, plain⟩ := RowOperands.ownRoot_some owner
      rw [RowShape.path_root matched (locs.trans (RowEditEvents.resolve_own owner)) binding plain] at state
      cases state
    · exact RowOperands.place_not_state d (by rw [last]; simp : e ∈ d.node.evs)
        (RowKeyEdits.operand_place moved) z root

/-- Only assignment, swap and pop need the boundary's source and
selection proofs to type a final replacement. -/
def Replaces (e : Ev Ty) : Prop :=
  (∃ p src, e = .assign p src) ∨ (∃ p q, e = .swap p q) ∨ ∃ p x, e = .pop p x

theorem final_event (d : RowRun C P Ty) (quiet : d.node.beginsAtomic = false)
    {pre : List (Ev Ty)} {e : Ev Ty} (last : d.node.evs = pre ++ [e])
    {s : Store} {prior : List RowEvent} (cut : d.boundary pre s prior)
    {t : Ty} {o : ObjId} (root : d.R.rootTy d.st.frames d.m.store (.state o) = some t)
    (whole : holdsFitExcept d.R.tc s t ⟨.state o, []⟩ [] = true)
    (replace : Replaces e → holdsFitExcept d.R.tc d.store t ⟨.state o, []⟩ [] = true) :
    Leaves d t o := by
  by_cases edit : Replaces e
  · exact .inl (replace edit)
  by_cases update : ∃ p f args ws, e = .update p f args ws
  · obtain ⟨p, f, args, ws, rfl⟩ := update
    exact call_fit d quiet last (fn := f) (ws := ws) rfl cut root whole
  have same := other_final d last (fun p src eq => edit (.inl ⟨p, src, eq⟩))
    (fun p f args ws eq => update ⟨p, f, args, ws, eq⟩)
    (fun p q eq => edit (.inr (.inl ⟨p, q, eq⟩)))
    (fun p x eq => edit (.inr (.inr ⟨p, x, eq⟩))) cut o
  exact .inl (FitEdit.fit_of_same (RowOperands.get_congr same) whole)

/-- No begin can occur in a node with an open statement. -/
private theorem noBegin (d : RowWhole C P Ty) {x : String} (opened : d.b.openBinder d.j = some x) :
    d.node.beginsAtomic = false := by
  obtain ⟨fn, j, b, node, row⟩ := row_facts d.runs d.running d.ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (d.point.symm.trans row.point))
  obtain rfl := Option.some.inj (d.body.symm.trans row.body)
  obtain rfl := Option.some.inj (d.atNode.symm.trans row.hn)
  apply Bool.eq_false_iff.mpr
  intro begins
  obtain ⟨e, mem, yes⟩ := List.any_eq_true.mp begins
  have quiet := (row.quiet x (OpenStateRootTyped.label_of_open opened) e mem).1
  cases e <;> try cases yes
  exact quiet _ _ _ rfl

/-- Reduce the row check to preservation for an edited state. Silent rows
and handback use entry fit directly. -/
theorem assemble (d : RowWhole C P Ty) (fit : d.R.OpenFit d.m)
    (types : StatementBindings.BindersTyped d.R d.m)
    (boundaries : d.node.beginsAtomic = false → ∀ pre e s prior,
      d.node.evs = pre ++ [e] → d.boundary pre s prior →
      RowShape.WholeBoundary d.toRowRun pre s ∧
      (Replaces e → RowShape.WholeBoundary d.toRowRun (pre ++ [e]) d.store)) :
    openStateFit d.context d.m.store d.store d.f.act d.node d.ctl = true := by
  by_cases ends : ∃ n, d.ctl = .atomicEnd n
  · obtain ⟨n, eq⟩ := ends
    exact handback d fit types eq
  unfold openStateFit
  cases opened : d.b.openBinder d.j with
  | none =>
    simp only [RowRun.context, ctxAt, opened]
    cases eq : d.ctl <;> first | rfl | exact False.elim (ends ⟨_, eq⟩)
  | some x =>
    simp only [RowRun.context, ctxAt, opened]
    apply List.all_eq_true.mpr
    intro y hy
    have mem : y ∈ d.b.openBinders d.j := by simpa only [Body.openBinders, opened] using hy
    obtain ⟨t, o, decl, bound, whole⟩ := entry d fit types mem
    simp only [decl, bound]
    have after : Leaves d.toRowRun t o := by
      by_cases changed : ∃ a : RowAccess d.toRowRun,
          a.access.kind ≠ .read ∧ a.access.place.root = .state o
      · have quiet := noBegin d opened
        rcases List.eq_nil_or_concat d.node.evs with empty | ⟨pre, e, last⟩
        · obtain ⟨a, _⟩ := changed
          have lt := RowFormedStep.access_index d.toRowRun a
          rw [d.access_count, empty] at lt
          exact False.elim (Nat.not_lt_zero _ lt)
        rw [List.concat_eq_append] at last
        obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists pre ⟨[e], last.symm⟩
        obtain ⟨before, replace⟩ := boundaries quiet pre e s prior last cut
        exact final_event d.toRowRun quiet last cut (rootType d types mem decl bound)
          (before.2.2 y t _ mem decl bound) (fun h => (replace h).2.2 y t _ mem decl bound)
      · have same := unchanged d.toRowRun o (fun a wr eq => changed ⟨a, wr, eq⟩)
        exact .inl (FitEdit.fit_of_same (RowOperands.get_congr same) whole)
    rcases after with full | ⟨p, fn, args, ws, last, consumes, except⟩
    · exact holdsFit_mono (fun _ h => by cases h) full
    obtain ⟨s, prior, cut⟩ := d.toRowRun.boundary_exists d.node.evs.dropLast (List.dropLast_prefix _)
    obtain ⟨a, _, pending, _⟩ := update_take d.toRowRun (StructuralRow.split_last last) cut consumes
    have acts := d.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    rw [pending] at except
    unfold RowRun.context ctxAt at consumes
    rcases RowEdits.update_call acts.2 pending last with
      ⟨_, _, _, call⟩ | ⟨_, _, _, _, _, host⟩
    · simpa only [last, call, consumes, ↓reduceIte] using except
    · simpa only [last, host, consumes, ↓reduceIte] using except

/-- Resolve the actual node and execution result. Only a completed row
needs the event proof. -/
theorem ofCompleted {R : SeqRun C P Ty} {m : Machine P}
    (runs : R.ReachedWith (fun _ => True) m)
    (completed : ∀ d : StepRow C P Ty, d.R = R → d.m = m →
      openStateFit d.whole.context d.m.store d.store d.f.act d.node d.ctl = true)
    (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat)
    (running : R.Running m s st f) (point : R.nodeOf f.point = some (fn, j)) :
    rowStateFit (nodeAt? R.tc R.prog R.pr fn j) m.store f.act
      (execRow st.reach (Code.rowAt R.code f.point f.act) m.store []) = true := by
  cases result : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
  | stuck why => unfold rowStateFit; split <;> first | rfl | contradiction
  | ok store events ctl =>
    cases lookup : nodeAt? R.tc R.prog R.pr fn j with
    | none => rfl
    | some data =>
      obtain ⟨c, input, node⟩ := data
      obtain ⟨b, body, ins, atNode, rfl⟩ := nodeAt?_some lookup
      obtain ⟨_, pass⟩ := Joins.final_pass runs.1.1 runs.1.2.1 body
      let d : StepRow C P Ty :=
        { R, m, strand := s, st, f, fn, j, b, node, input, output := _, store, events, ctl,
          runs, running, point, body, atNode, state := Realized.stateAt_of body ins,
          out := SeqRun.outAt_of (R := R) body (pass.atNode (List.getElem?_eq_some_iff.mp atNode).1).after,
          result }
      exact completed d rfl rfl

end Kernel.OpenStateRow
