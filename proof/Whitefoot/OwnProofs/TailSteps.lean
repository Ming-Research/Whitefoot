module

public import Whitefoot.OwnProofs.EntryKeySets
public import Whitefoot.OwnProofs.OtherSteps
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.OwnProofs.StepSharesCalls
public import Whitefoot.OwnProofs.TailPassed

/-!
# A self-tail transfer keeps the agreement of the frames

A self-tail transfer puts a new activation of the function in place of the
running one, which it will end after the releases it owes [FN-10].

The new frame starts as a called one does: its parameters receive what the row
passed (`RowDone.tailValues`), the rows of two of them are apart where one
writes (`rows_apart`), and no key set they depend on is under a place the new
activation may write (`keys_apart`). All that was passed lies in roots the
callers name too, so the types of the callers alone judge it
(`passed_type`).

The frames below wait on the new activation as they waited on the replaced
one. It returns to the same places, and it may write only under what the
replaced one may (`narrow`), which each of them allows already.
-/

@[expose] public section


namespace Kernel
namespace TailSteps

open UpdateReturn

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty} {callers : List (Frame P)} {entry : P}
  {bindings : List (String × Held)} {rel : List (Place × (Owned → List ObjId))} {act : ActId}

/-! ## The node -/

/-- The node of a self-tail call begins no atomic statement. -/
theorem no_begin (ctl : d.ctl = .tail entry bindings rel) :
    ∀ e ∈ d.node.evs, ∀ n p guard, e ≠ .atomicBegin n p guard := by
  obtain ⟨pre, post, ws, dest, eargs, events, _⟩ := d.checkedTail ctl
  rintro e he n p guard rfl
  have mem : Ev.call d.fn eargs ws dest true ∈ d.node.evs := by rw [events]; simp
  rw [d.toRowRun.atomic_only he] at mem
  simp at mem

theorem quiet (ctl : d.ctl = .tail entry bindings rel) : d.node.beginsAtomic = false := by
  refine Bool.eq_false_iff.mpr fun begins => ?_
  unfold Node.beginsAtomic at begins
  obtain ⟨e, he, is⟩ := List.any_eq_true.mp begins
  cases e with
  | atomicBegin x p guard => exact no_begin ctl _ he x p guard rfl
  | _ => simp at is

/-- The values the transfer passes are bound in any activation without roots. -/
theorem entry_bindings (ctl : d.ctl = .tail entry bindings rel) (free : ∀ x v, (Root.binding act x, v) ∉ d.store.roots) :
    EntryBindings d.b d.store act bindings := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, bind⟩, _⟩ := d.checkedTail ctl
  exact ⟨free, bind.distinct, bind.names, bind.copies⟩

/-! ## The roots of what is passed -/

/-- What the transfer passes selects no binding of the running activation and no
state one of its statements holds. -/
theorem passed_outside (stack : d.st.frames = d.f :: callers) (ctl : d.ctl = .tail entry bindings rel) {n : String}
    {v : Held} {ts : List Place} (mem : (n, v) ∈ bindings) (targets : v.targets = some ts) {r : Root}
    (at' : ExitHistory.Selects ts v.base r) (off : ∀ o, r ≠ .word o) : RowEdits.Outside d r := by
  have outside := StackOrder.tail_outside d.toRowWhole ctl (n, v) mem ts targets
  refine ⟨SharesKept.of_points (Z := fun r => ∀ y, r ≠ .binding d.f.act y)
    ⟨fun q hq => outside_root (List.all_eq_true.mp outside.1 q hq),
      fun q hq => outside_root (List.all_eq_true.mp outside.2 q hq)⟩ (.inl at'), off, ?_⟩
  intro y binder o ks bound root
  subst root
  have leaves := StateHeld.row_leaves atomicStackHolds d.reached d.running stack d.ran
  have named := leaves.tails entry bindings rel ctl o ⟨n, v, ts, mem, targets, .inl at'⟩
  exact OpenBelow.binder_unnamed d.reached d.running d.point d.body binder
    ⟨_, _, bound, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ named

/-- So the callers declare its type as the whole stack does. -/
theorem passed_type (stack : d.st.frames = d.f :: callers) (ctl : d.ctl = .tail entry bindings rel) {n : String}
    {v : Held} {ts : List Place} (mem : (n, v) ∈ bindings) (targets : v.targets = some ts) {r : Root}
    (at' : ExitHistory.Selects ts v.base r) :
    d.R.rootTy callers d.store r = d.R.rootTy d.st.frames d.store r := by
  rw [RowShares.boundary_types d.toRowContext.toInput (quiet ctl) d.finalBoundary, row_types stack fun _ hx => hx]
  by_cases word : ∃ o, r = .word o
  · obtain ⟨o, rfl⟩ := word
    rfl
  exact callers_type stack (passed_outside stack ctl mem targets at' fun o eq => word ⟨o, eq⟩)

/-- The arguments' checks read the types of the roots they select alone. -/
theorem argument_types {tc : TypeCells Ty} {s : Store} {rt rt' : Root → Option Ty} {b : Body Ty}
    {args : List (String × Held)} {support : String → Held → Prop} (h : ArgumentValues tc s rt b args support)
    (same : ∀ n v, (n, v) ∈ args → ∀ ts, v.targets = some ts → ∀ q ∈ ts, rt' q.root = rt q.root) :
    ArgumentValues tc s rt' b args support := by
  have part {t : Ty} {q : Place} (eq : rt' q.root = rt q.root) (old : TargetAt tc s rt t q) : TargetAt tc s rt' t q :=
    ⟨old.present, old.fits, (EntriesTyped.typedAt_root eq).trans old.typed⟩
  have word {t : Ty} {q : Place} (eq : rt' q.root = rt q.root) (old : WordAt tc s rt t q) : WordAt tc s rt' t q :=
    ⟨old.present, old.fits, (wordTyped_congr eq rfl).trans old.word⟩
  refine ⟨h.owned, fun x t param v hv => ⟨?_, (h.reference x t param v hv).2⟩, h.selectors,
    fun x t param written q ks hv =>
      part (same _ _ hv _ rfl q (List.mem_singleton_self _)) (h.parts x t param written q ks hv)⟩
  have ref := (h.reference x t param v hv).1
  cases v with
  | owned => exact ref
  | ref q ks =>
    have eq := same _ _ hv _ rfl q (List.mem_singleton_self _)
    rcases ref with old | old
    · exact Or.inl (part eq old)
    · exact Or.inr (word eq old)
  | range base es ks =>
    obtain ⟨ok, e, elem, all⟩ := ref
    exact ⟨ok, e, elem, fun q hq => part (same _ _ hv _ rfl q hq) (all q hq)⟩

/-- Above the callers the new activation gives no root but its own bindings a
type: it holds no reference in the binding of a statement. -/
theorem entered_types {g : Frame P} (point : g.point = entry) (here : g.act = act)
    (enter : d.R.nodeOf entry = some (d.fn, 0)) (bind : EntryBindings d.b d.store act bindings)
    (low : ∀ w ∈ callers, d.R.order.rank w.act < d.R.order.rank act) {r : Root} (out : ∀ x, r ≠ .binding act x) :
    d.R.rootTy (g :: callers) (bindArgs d.store act bindings) r = d.R.rootTy callers d.store r := by
  rw [← (BelowView.bind (rank := d.R.order.rank) d.store act bindings).rootTy_eq (R := d.R) low r]
  cases r with
  | binding a x =>
    have ne : act ≠ a := fun eq => out x (by rw [eq])
    simp [SeqRun.rootTy, stackRootTy, here, ne]
  | state o =>
    have none_ : ∀ x, d.store.root? (.binding act x) = none := fun x => by
      cases found : d.store.root? (.binding act x) with
      | none => rfl
      | some v => exact (bind.fresh x v (ov_root?_mem found)).elim
    have fresh := StatementBindings.fresh_entry (R := d.R) (t := bindArgs d.store act bindings) (c := g) d.reached rfl
      none_ ⟨d.fn, enter, by rw [d.body]; exact bind.names⟩ point here
    have pointed : d.R.nodeOf g.point = some (d.fn, 0) := by rw [point]; exact enter
    have no : (d.b.atomicBinders.find? fun x =>
        (bindArgs d.store act bindings).root? (.binding g.act x) == some (.ref ⟨.state o, []⟩)) = none :=
      List.find?_eq_none.mpr fun x hx held =>
        fresh d.fn 0 d.b pointed d.body x hx _ [] (beq_iff_eq.mp held)
    simp only [SeqRun.rootTy, stackRootTy, List.findSome?_cons, pointed, d.body, Option.bind_some, no,
      Option.bind_none]
  | _ => rfl

/-! ## What the new activation may write -/

/-- Each argument the transfer passes to a parameter a row entry names is
formed before the call as after the row. -/
theorem formed_before (ctl : d.ctl = .tail entry bindings rel) {pre post : List (Ev Ty)}
    {eargs : List (Arg Ty)} {ws : List (RPlace Ty)} {dest : List String}
    (events : d.node.evs = pre ++ .call d.fn eargs ws dest true :: post) (exits : ∀ y ∈ post, y.isScopeExit = true)
    (bind : EntryBindings d.b d.store act bindings)
    (call : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act (d.captures pre).input d.b bindings
      eargs 0) {before : Store} {prior : List RowEvent} (cut : d.boundary pre before prior) :
    ∀ e i p v, RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act (d.captures pre).input d.b eargs 0 e i
      p v → resolveFormation d.context (d.R.val d.m d.f) before d.f.act [] p = v.sel? := by
  intro e i p v row
  obtain ⟨t, param, typed⟩ := row.param
  obtain ⟨w, hw, i', p', eq, actual, _, arg, _⟩ := call.atParam bind param
  obtain rfl : i = i' := eq
  obtain rfl : p = p' := Arg.ref.inj (Option.some.inj (row.actual.symm.trans actual))
  obtain ⟨z, picked, _⟩ := arg.walk.concrete
  have formed := arg.formed.trans picked
  have away := d.tailAway ctl hw picked
  have cross : CrossesOutside d p := fun q hq => d.tailSelectors ctl hw picked q (by
    rw [arg.keys]
    exact List.mem_append_right _ hq)
  exact (((call.origin row.actual typed arg).outer formed away cross).formedAt (d.tailAgree events exits cut) formed
    away cross).trans (formed.symm.trans row.selection.formed)

/-- On entry two parameters of which the row writes one select apart: the call
compared the arguments (`refArgsApart`). -/
theorem rows_apart (ctl : d.ctl = .tail entry bindings rel) (bind : EntryBindings d.b d.store act bindings) :
    rowsApartHeld (bindArgs d.store act bindings) d.b act = true := by
  obtain ⟨pre, post, ws, dest, eargs, events, exits, _, call, _⟩ := d.checkedTail ctl
  obtain ⟨G, shared⟩ := d.shared
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  obtain ⟨before, prior, cut⟩ := d.toRowRun.boundary_exists pre hp
  obtain ⟨facts, roots⟩ := d.comparisonAt cut
  obtain ⟨_, formed, _, _, _, _, _, compared, _⟩ := d.reached.1
  have params : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
  unfold refArgsApart at compared
  have check := ReleaseOwners.check_at (R := d.R) _ compared d.body d.atNode d.state events
  simp only [Ev.calledRow, d.body, Option.map_some, Bool.and_eq_true] at check
  have comp : ComparedRows d.context (d.captures pre).input d.b eargs 0 := by
    intro i p j k q hi hj hne l hl r hr
    rw [(d.capturePositions pre).2.2.1] at hl hr
    have hw := List.all_eq_true.mp check.2 (i, .writes, p) hi
    simp only [show (RowCat.writes != .writes) = false from rfl, Bool.false_or] at hw
    have hp := List.all_eq_true.mp hw (j, k, q) hj
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hp
    have apart := List.all_eq_true.mp (List.all_eq_true.mp hp l hl) r hr
    simp [overlapsLoc] at apart
    exact apart
  exact call.rowsApart bind (fun e he => rowParameter params (List.mem_of_getElem? d.body) he) comp
    (RowEdit.prefix_good (d := d.toRowRun) hp) (d.sharedAt shared.1 cut) facts roots d.grounded
    (StatesApart.at_boundary d.toRowContext.toInput cut) (formed_before ctl events exits bind call cut)

private theorem held_places {path : RowPath} {v : Held} {q : Place} (h : q ∈ heldRowPlaces path (some v)) :
    q ∈ ovPlaces (rowSels path.steps v.sel?) := by
  unfold heldRowPlaces at h
  rw [Option.bind_some] at h
  cases found : rowSels path.steps v.sel? with
  | none => simp [found] at h
  | some x =>
    rw [found] at h
    exact h

/-- What an entry of the row selects in the new activation lies under what an
entry selects in the replaced one. -/
private theorem entry_under (ctl : d.ctl = .tail entry bindings rel) (bind : EntryBindings d.b d.store act bindings)
    {r : RowEntry} (hr : r ∈ d.b.row) (writes : r.cat = .writes) {q : Place}
    (hq : q ∈ heldRowPlaces r.path ((bindArgs d.store act bindings).root? (.binding act (entryName r.path.param)))) :
    (∃ e ∈ d.b.row, e.cat = .writes ∧
      ∃ z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))), z.covers q = true) ∧
    (d.b.structural d.R.tc r.path.place = true → ∃ e ∈ (d.b.structuralRow d.R.tc).row, e.cat = .writes ∧
      ∃ z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        z.covers q = true) := by
  obtain ⟨pre, _, _, _, eargs, _, _, _, call, first⟩ := d.checkedTail ctl
  obtain ⟨sa, eargs', first', all⟩ := CallScope.tail_passed d.toRowWhole ctl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (first.symm.trans first'))
  obtain ⟨v, p, _, i, t, mem, _, _, actual, param, written, cover⟩ := all r hr writes
  rw [bind.lookup mem] at hq
  refine ⟨cover d.b.row (CallScope.tail_under d.toRowWhole first written) q (held_places hq), fun parts => ?_⟩
  obtain ⟨w, hw, i', p', eq, actual', typed, arg, _⟩ := call.atParam bind (k := i) param
  obtain rfl : i = i' := eq
  obtain rfl : p = p' := Arg.ref.inj (Option.some.inj (actual.symm.trans actual'))
  have same : w = v := by
    obtain ⟨u, one, two, _⟩ := entry_pair bind.names bind.copies (List.mem_of_getElem? param)
    exact (Option.some.inj ((bind.lookup hw).symm.trans (bind.lookup one))).trans
      (Option.some.inj ((bind.lookup two).symm.trans (bind.lookup mem)))
  subst same
  have row : RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act (d.captures pre).input d.b eargs 0 r i p
      w := ⟨⟨t, param, typed⟩, actual, arg⟩
  exact cover _ (CallScope.tail_under_structural d.toRowWhole first written (row.structural bind.distinct hq parts)) q
    (held_places hq)

/-- No entry of the row selects a frozen value's place in the new activation. -/
theorem write_unfrozen (ctl : d.ctl = .tail entry bindings rel) (bind : EntryBindings d.b d.store act bindings)
    {r : RowEntry} (hr : r ∈ d.b.row) (writes : r.cat = .writes) {q : Place}
    (hq : q ∈ heldRowPlaces r.path ((bindArgs d.store act bindings).root? (.binding act (entryName r.path.param)))) :
    q.root.isFrozen = false := by
  obtain ⟨e, he, cat, w, hw, covers⟩ := (entry_under ctl bind hr writes hq).1
  rw [ov_frozen_covers covers]
  exact d.toRowContext.entry_unfrozen he cat hw

/-- Carry the original caller's structural write boundary across a replacement.
The full row checks the transfer, even when only a subset of its entries
selects the places that can invalidate a waiting reference. -/
theorem structuralWithin (ctl : d.ctl = .tail entry bindings rel)
    (bind : EntryBindings d.b d.store act bindings) {chosen : Place → Prop}
    (old : CallScope.Within chosen (d.b.structuralRow d.R.tc) d.f.act d.m.store) :
    CallScope.Within chosen (d.b.structuralRow d.R.tc) act (bindArgs d.store act bindings) := by
  intro r hr writes h found q hq
  obtain ⟨inRow, parts⟩ := List.mem_filter.mp hr
  have selected := CallScope.held_places (path := r.path) hq
  rw [← found] at selected
  obtain ⟨e, he, hw, z, hz, covers⟩ := (entry_under ctl bind inRow writes selected).2 parts
  obtain ⟨c, hc, above⟩ := old.entry he hw hz
  exact ⟨c, hc, ov_covers_trans above covers⟩

/-- The new activation may write only under what the replaced one may, and at
structural paths only under what it may there. -/
theorem narrow (ctl : d.ctl = .tail entry bindings rel) (bind : EntryBindings d.b d.store act bindings)
    (ne : act ≠ d.f.act) :
    WritesNarrow (writeEntryPlaces (bindArgs d.store act bindings) d.b d.f.act)
        (writeEntryPlaces (bindArgs d.store act bindings) d.b act) ∧
      WritesNarrow (writeEntryPlaces (bindArgs d.store act bindings) (d.b.structuralRow d.R.tc) d.f.act)
        (writeEntryPlaces (bindArgs d.store act bindings) (d.b.structuralRow d.R.tc) act) := by
  have same (n : String) : d.m.store.root? (.binding d.f.act (entryName n)) =
      (bindArgs d.store act bindings).root? (.binding d.f.act (entryName n)) := by
    rw [bindArgs_other _ _ _ _ fun x eq => ne (Root.binding.inj eq).1.symm, KeySetCalls.entries_same d]
  constructor
  all_goals
    intro q hq
    obtain ⟨r, hr, hq⟩ := List.mem_flatMap.mp hq
    split at hq
    rotate_left
    · cases hq
    rename_i cat
  · obtain ⟨e, he, writes, z, hz, covers⟩ := (entry_under ctl bind hr (beq_iff_eq.mp cat) hq).1
    rw [same] at hz
    exact ⟨z, entryWrite he writes hz, covers⟩
  · obtain ⟨inRow, parts⟩ := List.mem_filter.mp hr
    obtain ⟨e, he, writes, z, hz, covers⟩ := (entry_under ctl bind inRow (beq_iff_eq.mp cat) hq).2 parts
    rw [same] at hz
    exact ⟨z, entryWrite he writes hz, covers⟩

/-- No key set what is passed depends on is under a place the new activation may
write, and each lies outside it. -/
theorem keys_apart (ctl : d.ctl = .tail entry bindings rel) (bind : EntryBindings d.b d.store act bindings)
    (outside : StackOrder.ArgumentsOutside act bindings) :
    entryKeysApart (bindArgs d.store act bindings) d.b act := by
  obtain ⟨pre, post, ws, dest, eargs, events, exits, _, call, _⟩ := d.checkedTail ctl
  obtain ⟨G, shared⟩ := d.shared
  have hp : pre <+: d.node.evs := ⟨_, events.symm⟩
  obtain ⟨before, prior, cut⟩ := d.toRowRun.boundary_exists pre hp
  have good := RowEdit.prefix_good (d := d.toRowRun) hp
  have params : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  rintro q ⟨x, _, held, root, hq⟩
  have mem : (entryName x.1, held) ∈ bindings := by
    rcases bindArgs_roots d.store act bindings _ (ov_root?_mem root) with old | ⟨_, _, hz, eq⟩
    · exact (bind.fresh _ _ old).elim
    · cases eq
      exact hz
  constructor
  · obtain ⟨ts, places⟩ := StateLanding.targets_of_selector hq
    exact List.all_eq_true.mp (outside _ mem ts places).2 q
      (by simp [RefSupport.places, Held.support, hq])
  intro r hr writes p hp
  obtain ⟨i, a, v, row, copy, _⟩ := call.rowActual (e := r) bind
    (rowParameter params (List.mem_of_getElem? d.body) hr)
  have under := (entry_under ctl bind hr writes hp).1
  have nf := write_unfrozen ctl bind hr writes hp
  rw [copy] at hp
  obtain ⟨l, hl, y, hy, left⟩ := row.operand call good (d.sharedAt shared.1 cut)
    (RowBinding.boundary_ranges (d := d.toRowContext.toInput) cut) (formed_before ctl events exits bind call cut r i a v row) hp nf
  have written := row.substituted hr
  rw [writes] at written
  have within : l.extend (r.path.steps.map RowStep.toStepR) ∈ resolve (d.captures pre).input (r.path.subst a) := by
    rw [RowComparison.resolve_row_subst]
    exact List.mem_map_of_mem hl
  have named : entryName x.1 ∈ d.b.boundNames := by
    rw [← bind.names]
    exact List.mem_map_of_mem mem
  rcases bound_name_cases named with ⟨t, own⟩ | ⟨z, t, param, which⟩
  · exfalso
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp own
    obtain ⟨w, hm, o, eq, _⟩ := call.atParam bind hk
    have same : held = w := Option.some.inj ((bind.lookup mem).symm.trans (bind.lookup hm))
    rw [same, eq] at hq
    simp [Held.selectors] at hq
  · obtain ⟨w, one, two, _⟩ := entry_pair bind.names bind.copies param
    have here : (entryName x.1, w) ∈ bindings := which.elim (fun e => e.symm ▸ one) (fun e => e.symm ▸ two)
    have same : held = w := Option.some.inj ((bind.lookup mem).symm.trans (bind.lookup here))
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp param
    obtain ⟨w', hm, j, c, pos, actual, typed, arg, _⟩ := call.atParam bind hk
    have same' : w = w' := Option.some.inj ((bind.lookup one).symm.trans (bind.lookup hm))
    rw [same, same'] at hq
    obtain ⟨rt, x, agree, fresh, keys⟩ := d.tailFormed ctl events exits call cut hm actual
      (by obtain rfl : k = j := pos; simp [paramTys, d.body, hk]) typed arg
    have passed : c ∈ (Ev.call d.fn eargs ws dest true).refArgs :=
      List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? actual, rfl⟩
    have clear : ∀ z, EntryKey d.m.store d.b d.f.act z → p.covers z = false := by
      intro z key
      cases hit : p.covers z with
      | false => rfl
      | true =>
        obtain ⟨e, he, cat, w, hw, covers⟩ := under
        have miss := (shared.2.2 z key).2 e he cat w hw
        rw [ov_covers_trans covers hit] at miss
        cases miss
    exact KeySetCalls.argument_missed shared (no_begin ctl) events cut passed
      (KeySetCalls.typed_direct typed.referent) (RowBinding.fresh_suffix fresh) agree fresh
      (sub := substRow d.b eargs 0) (ws := ws) (by simp [Ev.calledRow, d.body]) written within left hy nf clear
      (keys q hq)

/-! ## The frames that wait -/

/-- The condition a waiting frame was called under stays under a frame above it
that may write less. -/
theorem waits_narrow {edge : Option WaitEdge} {tc : TypeCells Ty} {prog : OwnProgram Ty} {pr : Nat → Nat → Query Ty → Bool} {store : Store}
    {fn r fa : Nat} {actg old new : ActId} {dests : List Place} {b : Body Ty} (body : prog[fa]? = some b)
    (writes : WritesNarrow (writeEntryPlaces store b old) (writeEntryPlaces store b new))
    (parts : WritesNarrow (writeEntryPlaces store (b.structuralRow tc) old)
      (writeEntryPlaces store (b.structuralRow tc) new))
    (held : waitsHeld tc prog pr store fn r actg fa old dests edge = true) :
    waitsHeld tc prog pr store fn r actg fa new dests edge = true := by
  unfold waitsHeld at held ⊢
  cases hb : prog[fn]? with
  | none => simp [hb] at held
  | some g =>
    simp only [hb, body, Bool.and_eq_true] at held ⊢
    obtain ⟨calls, view⟩ := held
    refine ⟨calls, ?_⟩
    cases ha : ((analyzeBody tc (pr fn) g).pass.ins[r]?).bind id with
    | none => simp [ha] at view
    | some a =>
      simp only [ha, Bool.and_eq_true] at view ⊢
      exact ⟨writes.keeps view.1, parts.keepsStructural view.2⟩

/-- The frames below wait on a frame that replaces the one above them, at the
same point with the same saved places, where the first of them may. -/
theorem replaced_above {R : SeqRun C P Ty} {m : Machine P} {frames : List (Frame P)} {a : Frame P} {act : ActId}
    {origin : StrandId} {children : List StrandId} (waits : ∀ g, R.WaitsHeldAt m g a →
      R.WaitsHeldAt m g { a with act, origin, children }) : ∀ {gs : List (Frame P)} {holes : List Place},
    R.SuspendedAgree m frames holes a gs → R.SuspendedAgree m frames holes { a with act, origin, children } gs
  | [], _, _ => True.intro
  | g :: _, _, h => by
    simp only [SeqRun.SuspendedAgree] at h ⊢
    exact ⟨h.1, waits g h.2.1, h.2.2.1, h.2.2.2⟩

/-- A view below one level is a view below each lower one. -/
theorem view_lower {rank : ActId → Nat} {n k : Nat} {u v : Store} (h : BelowView rank n u v)
    (le : k ≤ n) : BelowView rank k u v := by
  have up : ∀ r, RootBelow rank k r → RootBelow rank n r := by
    intro r hr
    cases r with
    | binding a x => exact Nat.lt_of_lt_of_le hr le
    | _ => trivial
  exact ⟨fun r hr => h.root r (up r hr), fun p hp => h.existsAt p (up _ hp),
    fun a ha => h.members a (Nat.lt_of_lt_of_le ha le)⟩

/-! ## The step -/

/-- The transfer replaces the running frame, binds the arguments in the new
activation and records the references they are. -/
theorem _root_.Kernel.SeqRun.StepFrom.tailControl {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId}
    {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: callers)
    (hr : R.result m st f = .ok store evs (.tail entry bindings rel)) :
    let act : ActId := (f.origin, ((m.afterRow s store evs).counts f.origin).acts)
    m'.store = bindArgs store act bindings ∧
      m'.trace = ((m.afterRow s store evs).emit s (bindEvents act bindings)).trace ∧
      ∃ X : Strand P, m'.strands = Strands.setL m.strands X ∧ X.id = s ∧ X.mode = .run ∧ X.holding = st.holding ∧
        X.frames = { point := entry, act, dests := f.dests, origin := f.origin } :: callers := by
  intro act
  obtain rfl := h.strandId
  obtain ⟨n, e, hc, rfl⟩ := h.control hp hm hs hr
  have strands := Strands.tail_strands hc
  have stored := Strands.tail_store hc
  rw [Machine.afterRow_strands] at strands
  rw [Machine.afterRow_store] at stored
  refine ⟨stored, ?_, _, strands, rfl, hm, rfl, rfl⟩
  simp only [applyControl] at hc
  split at hc
  · cases hc
  split at hc
  · cases hc
  cases hc
  exact emit_trace_store _ _ _ _

section Lands
variable {m' : Machine P}

/-- The activation the transfer begins. -/
abbrev fresh (d : RowDone C P Ty) : ActId :=
  (d.f.origin, ((RowControl.rowMachine d).counts d.f.origin).acts)

/-- The frame it installs. -/
abbrev next (d : RowDone C P Ty) (entry : P) : Frame P :=
  { point := entry, act := fresh d, dests := d.f.dests, origin := d.f.origin }

theorem enters (ctl : d.ctl = .tail entry bindings rel) : d.R.nodeOf entry = some (d.fn, 0) := by
  have res := d.ran
  rw [ctl] at res
  exact (tail_binds d.reached.1 d.running d.point d.body d.atNode res).1

theorem lower (h : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers) :
    ∀ w ∈ d.f :: callers, d.R.order.rank w.act < d.R.order.rank (fresh d) := by
  have all := (h.rowBound d.running.2.2.2.1 d.running.2.2.2.2.1 stack d.ran).2
  rw [stack, h.strandId] at all
  exact all

theorem free (h : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers) :
    fresh d ∉ d.store.acts ∧ ∀ x v, (Root.binding (fresh d) x, v) ∉ d.store.roots := by
  have all := h.callFresh d.running.2.2.2.1 d.running.2.2.2.2.1 stack d.ran
  rw [h.strandId] at all
  exact ⟨all.1, all.2.2.1⟩

/-- A self-tail transfer has no waiting copy of the old top frame.
Use the actual arguments of its replacement to recover both bindings. -/
theorem inherited_tail (step : d.R.StepFrom d.m d.strand d.st m')
    (stack : d.st.frames = d.f :: callers) (ctl : d.ctl = .tail entry bindings rel)
    {b : Body Ty} {original formal : String} {ty : Ty} {z : Sel} {h : Held}
    (body : d.R.prog[0]? = some b) (read : b.inRow original = true)
    (old : EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) original d.m.store
      (d.R.rootTy d.st.frames d.m.store) ty z)
    (param : (formal, ty, BindMode.ref) ∈ d.b.params) (arg : (formal, h) ∈ bindings)
    (sel : h.sel? = some z) :
    ∃ st, m'.strand? d.strand = some st ∧ st.frames = next d entry :: callers ∧
      EntryAnchors.TypedSelection d.R.tc b (Code.entryStart d.R.code) original m'.store
        (d.R.rootTy st.frames m'.store) ty z ∧
      EntriesTyped.FrozenBinding d.R.tc m'.store (d.R.rootTy st.frames m'.store) (fresh d) formal ty ∧
      EntriesTyped.FrozenBinding d.R.tc m'.store (d.R.rootTy st.frames m'.store) (fresh d) (entryName formal) ty := by
  have ran := d.ran
  rw [ctl] at ran
  obtain ⟨stored, _, st, strands, id, _, _, frames⟩ :=
    step.tailControl d.running.2.2.2.1 d.running.2.2.2.2.1 stack ran
  have found := SharesKept.own_strand step strands id
  have typed := EntryKeys.inherited_bind (d := d) step found frames stored body read old
  have bind := entry_bindings ctl (free step stack).2
  exact ⟨st, found, frames, typed, EntryKeys.inherited_copies typed stored bind param arg sel
    (d.tailRanges ctl (formal, h) arg)⟩

theorem ranges (ctl : d.ctl = .tail entry bindings rel) :
    rangesWellFormed (bindArgs d.store act bindings) = true := by
  refine List.all_eq_true.mpr fun z hz => ?_
  rcases bindArgs_roots d.store act bindings z hz with old | ⟨x, held, hx, rfl⟩
  · exact List.all_eq_true.mp (SharesKept.ranges_after d) z old
  · exact d.tailRanges ctl _ hx _

private theorem replacement_values (stack : d.st.frames = d.f :: callers)
    (ctl : d.ctl = .tail entry bindings rel) :
    ArgumentValues d.R.tc d.store (d.R.rootTy callers d.store) d.b bindings
      (LiveSupport d.R.lent d.store) :=
    argument_types (d.tailValues rowBoundarySelected ctl).1 fun _ _ mem _ targets q hq =>
      passed_type stack ctl mem targets (.inl ⟨q, hq, rfl⟩)

/-- Removing the top frame retains the declaration of each head that
supports a frozen argument. A selector cannot name a statement state
of the departing frame, and a caller binding is outside it. -/
theorem replacement_positions (stack : d.st.frames = d.f :: callers) (ctl : d.ctl = .tail entry bindings rel) :
    ArgumentPositions d.R.tc d.store (d.R.rootTy callers d.store) d.b bindings := by
  intro x t param v mem z pick frozen
  obtain ⟨y, selected, _, support⟩ := (d.tailEvidence rowBoundarySelected ctl).2 x t param v mem
  obtain rfl : y = z := Option.some.inj (selected.symm.trans pick)
  obtain ⟨q, k, a, pos, origin⟩ := support frozen
  refine ⟨q, k, a, pos.kept_root (.of_all fun _ => rfl) rfl ?_⟩
  rw [RowShares.boundary_types d.toRowContext.toInput (quiet ctl) d.finalBoundary, row_types stack fun _ hx => hx]
  by_cases word : ∃ o, q.root = .word o
  · obtain ⟨o, eq⟩ := word
    rw [eq]
    rfl
  apply callers_type stack
  refine ⟨?_, fun o eq => word ⟨o, eq⟩, ?_⟩
  · rcases origin with sel | ⟨name, binding, distinct⟩
    · exact d.tailSelectors ctl mem pick q sel
    · intro n eq
      exact distinct (Root.binding.inj (eq.symm.trans binding)).1
  · intro n binder o ks bound root
    rcases origin with sel | ⟨_, binding, _⟩
    · have leaves := StateHeld.row_leaves atomicStackHolds d.reached d.running stack d.ran
      have named := leaves.tails entry bindings rel ctl o
        ⟨x, v, _, mem, OuterEntry.sel_targets pick, .inr ⟨q, sel, root⟩⟩
      exact OpenBelow.binder_unnamed d.reached d.running d.point d.body binder
        ⟨_, _, bound, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ named
    · cases binding.symm.trans root

/-- A tail transfer removes the old top before typing the new frame.
A handle of the discarded activation cannot supply a surviving route. -/
theorem replacement_frame_positions (h : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (ctl : d.ctl = .tail entry bindings rel) :
    EntriesTyped.FramePositions d.R.tc m'.store (d.R.rootTy (next d entry :: callers) m'.store)
      d.b (fresh d) (entryState d.b) := by
  have ran := d.ran
  rw [ctl] at ran
  have stored := (h.tailControl d.running.2.2.2.1 d.running.2.2.2.2.1 stack ran).1
  have bind := entry_bindings ctl (free h stack).2
  have low : ∀ w ∈ callers, d.R.order.rank w.act < d.R.order.rank (fresh d) := fun w hw =>
    lower h stack w (List.mem_cons_of_mem _ hw)
  rw [stored]
  exact bind.framePositions (replacement_values stack ctl) (replacement_positions stack ctl)
    (fun r out => entered_types rfl rfl (enters ctl) bind low out)

theorem replacement_bindings (h : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (ctl : d.ctl = .tail entry bindings rel) :
    EntriesTyped.FrameBindings d.R.tc m'.store (d.R.rootTy (next d entry :: callers) m'.store)
      d.b (fresh d) (entryState d.b) := by
  exact (replacement_frame_positions h stack ctl).bindings

/-- Read the frame and its supporting positions from the actual strand
after the tail step. -/
theorem tail_positions (h : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (ctl : d.ctl = .tail entry bindings rel) :
    ∃ st g, m'.strand? d.strand = some st ∧ st.frames = g :: callers ∧
      g.point = entry ∧ d.R.nodeOf entry = some (d.fn, 0) ∧
      EntriesTyped.FramePositions d.R.tc m'.store (d.R.rootTy st.frames m'.store) d.b g.act (entryState d.b) := by
  have ran := d.ran
  rw [ctl] at ran
  obtain ⟨_, _, st, strands, id, _, _, frames⟩ :=
    h.tailControl d.running.2.2.2.1 d.running.2.2.2.2.1 stack ran
  refine ⟨st, next d entry, SharesKept.own_strand h strands id, frames, rfl, enters ctl, ?_⟩
  rw [frames]
  exact replacement_frame_positions h stack ctl

/-- The new frame agrees with the entry state of its function. -/
theorem entry_agrees (h : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (ctl : d.ctl = .tail entry bindings rel) (stored : m'.store = bindArgs d.store (fresh d) bindings)
    (traced : m'.trace = ((RowControl.rowMachine d).emit d.strand (bindEvents (fresh d) bindings)).trace) :
    d.R.FrameAgreesAt m' (next d entry :: callers) (next d entry) [] [] := by
  obtain ⟨unacted, clean⟩ := free h stack
  have bind := entry_bindings ctl clean
  have low : ∀ w ∈ callers, d.R.order.rank w.act < d.R.order.rank (fresh d) := fun w hw =>
    lower h stack w (List.mem_cons_of_mem _ hw)
  have res := d.ran
  rw [ctl] at res
  have bases : BasesOutside d.b (fresh d) bindings := by
    have before := tailBasesOutside d.reached d.running res d.b
    rw [Machine.afterRow_counts] at before
    show BasesOutside d.b (d.f.origin, ((d.m.afterRow d.strand d.store d.events).counts d.f.origin).acts) bindings
    rw [Machine.afterRow_counts]
    exact before
  have values := replacement_values stack ctl
  apply d.reached.atEntry (f := next d entry) (enters ctl) d.body
    (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp d.atNode).1)
  rw [stored, traced]
  exact bind.agree unacted values bases (SharesKept.ranges_after d)
    (fun r out => entered_types rfl rfl (enters ctl) bind low out) (rows_apart ctl bind) _ _
    (afterRow_record (ExitHistory.recording d.reached) _ _ _) _

/-- The frames below agree, each as it waited on the replaced activation. -/
theorem callers_agree (h : d.R.StepFrom d.m d.strand d.st m') (stack : d.st.frames = d.f :: callers)
    (before : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) (ctl : d.ctl = .tail entry bindings rel)
    (stored : m'.store = bindArgs d.store (fresh d) bindings)
    (traced : m'.trace = ((RowControl.rowMachine d).emit d.strand (bindEvents (fresh d) bindings)).trace)
    {X : Strand P} (own : m'.strand? d.strand = some X) (frames : X.frames = next d entry :: callers) :
    d.R.SuspendedAgree m' (next d entry :: callers) [] (next d entry) callers := by
  have store : (RowControl.rowMachine d).store = d.store := Machine.afterRow_store _ _ _ _
  have record : (RowControl.rowMachine d).record = true :=
    afterRow_record (ExitHistory.recording d.reached) _ _ _
  have bind := entry_bindings ctl (free h stack).2
  have lt : d.R.order.rank d.f.act < d.R.order.rank (fresh d) := lower h stack d.f List.mem_cons_self
  have low : ∀ w ∈ callers, d.R.order.rank w.act < d.R.order.rank (fresh d) := fun w hw =>
    lower h stack w (List.mem_cons_of_mem _ hw)
  have ne : fresh d ≠ d.f.act := fun eq => by
    rw [eq] at lt
    exact Nat.lt_irrefl _ lt
  -- the callers' own types judge them after the row
  have waits := RowControl.waits_after_row d stack before
  rw [ctl] at waits
  have old := ReturnStep.below_retyped stack before (quiet ctl) (SharesKept.roots_nodup d.reached d.ran) store callers
    [] d.f (by rw [stack]; exact List.suffix_refl _) waits
  -- and nothing they name changes as the arguments are bound
  have wide : BelowView d.R.order.rank (d.R.order.rank (fresh d)) d.store (bindArgs d.store (fresh d) bindings) :=
    BelowView.bind _ _ _
  have view : BelowView d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store m'.store := by
    rw [store, stored]
    exact view_lower wide (Nat.le_of_lt lt)
  have closed : EarlierRefs d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store := by
    rw [store]
    exact earlierAfterRow d.reached d.running d.ran _
  have keys : KeysBelow d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store := by
    rw [store]
    exact keysAfterRow d.reached d.running d.ran _
  have types : ∀ r, RootBelow d.R.order.rank (d.R.order.rank d.f.act) r → d.R.rootTy (next d entry :: callers) m'.store r =
      d.R.rootTy callers (RowControl.rowMachine d).store r := by
    intro r hr
    rw [store, stored]
    refine entered_types rfl rfl (enters ctl) bind low fun x eq => ?_
    rw [eq] at hr
    exact Nat.lt_irrefl _ (Nat.lt_trans hr lt)
  have valid : KeepsHeldValid d.R.order.rank (d.R.order.rank d.f.act) (RowControl.rowMachine d).store
      (RowControl.rowMachine d).trace m'.trace := by
    rw [traced]
    exact fun r _ _ _ _ _ hv => bindEvents_valid _ _ _ _ r record (.inl hv)
  have same : ∀ b : Body Ty, writeEntryPlaces m'.store b d.f.act =
      writeEntryPlaces (RowControl.rowMachine d).store b d.f.act := by
    rw [store, stored]
    exact wide.writes lt
  have moved : (d.R.valuedAt d.m).SuspendedAgree m' (next d entry :: callers) [] { d.f with point := entry } callers := by
    refine view.suspended (R := d.R) (above := d.f) closed keys types valid ?_ (BelowView.noChange _) same
      (callers_lower stack) rfl rfl ?_ old
    · rw [stored]
      exact ranges ctl
    · change d.R.nodeOf.functionAt entry = d.R.nodeOf.functionAt d.f.point
      simp [NodeMap.functionAt, enters ctl, d.point]
  have vals : ∀ z ∈ callers, d.R.val m' z = d.R.val d.m z := fun z hz =>
    (capturesKept_step d.m m' d.strand h.carries d.strand d.strand d.st X z z d.reached.2.2.1 h.goes h.2.2.1
      (by rw [stack]; exact List.mem_cons_of_mem _ hz) own rfl).2.2 _ _ _ _ stack hz frames hz
  have here := (SeqRun.suspendedAgree_valuedAt (R := d.R) (m := d.m) (x := m') (y := m')
    (frames := next d entry :: callers) rfl rfl [] _ callers vals).mp moved
  refine replaced_above (a := { d.f with point := entry }) (fun g wait => ?_) here
  obtain ⟨fn, r, fa, point, above, held⟩ := wait
  have above : d.R.nodeOf.functionAt entry = some fa := above
  refine ⟨fn, r, fa, point, above, ?_⟩
  simp only [NodeMap.functionAt, enters ctl] at above
  obtain rfl := Option.some.inj above
  obtain ⟨writes, parts⟩ := narrow ctl bind ne
  rw [stored] at held ⊢
  exact waits_narrow d.body writes parts held

end Lands

theorem _root_.Kernel.tailStepAgrees : TailStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs entry args rel h hp hm hs hr
  refine RowControl.ofRow (Q := fun R _ => R.AllAgree m') h hp hm hs hr fun d hd stack before ctl => ?_
  have res := d.ran
  rw [ctl] at res
  obtain ⟨stored, traced, X, strands, id, mode, _, frames⟩ :=
    hd.tailControl d.running.2.2.2.1 d.running.2.2.2.2.1 stack res
  have own := SharesKept.own_strand hd strands id
  refine OtherSteps.allAgree_replaced hd strands id (Strand.awaited_run mode) fun _ => ?_
  rw [frames]
  exact ⟨entry_agrees hd stack ctl stored traced, callers_agree hd stack before ctl stored traced own frames⟩

open SharesKept StepShares in
theorem _root_.Kernel.tailStepShares : TailStepShares := by
  intro C P Ty _ _ R m m' s st f callers store evs entry args rel hfrom hp hm hfr hres ended
  suffices all : R.AllShare m' from all ended
  have reach := hfrom.1
  have live := live_of hfrom
  have hs := hfrom.2.2.1
  have shares := hfrom.2.2.2.2.1
  have run := running_of hfrom hp hm hfr
  have reached := hfrom.next_reached
  obtain ⟨fn, j, b, node, a, out, at'⟩ := at_of_outside reach run hres
  let row : RowDone C P Ty := contextOf reach hfrom.2.2.2.2.2.1 run hfr hres at'
  have ctl : row.ctl = .tail entry args rel := rfl
  have after := after_row reach hfrom.2.2.2.2.2.1 run hfr hres at' (at'.unbegun fun _ _ _ eq => by cases eq)
  obtain ⟨stored, _, X, strands, id, _, _, stack⟩ := hfrom.tailControl hp hm hfr hres
  have bind : EntryBindings b store (fresh row) args := entry_bindings (d := row) ctl (free (d := row) hfrom hfr).2
  have low : ∀ w ∈ callers, R.order.rank w.act < R.order.rank (fresh row) := fun w hw =>
    lower (d := row) hfrom hfr w (List.mem_cons_of_mem _ hw)
  have enter : R.nodeOf entry = some (fn, 0) := enters (d := row) ctl
  have own := own_strand hfrom strands id
  have wf : rangesWellFormed m'.store = true := by
    rw [stored]
    exact ranges (d := row) ctl
  have unread : ∀ r, (∀ x, r ≠ .binding (fresh row) x) → m'.store.root? r = store.root? r := by
    intro r out
    rw [stored]
    exact bindArgs_other _ _ _ _ out
  have types : ∀ r, (∀ x, r ≠ .binding (fresh row) x) → R.rootTy X.frames m'.store r = R.rootTy callers store r := by
    intro r out
    rw [stack, stored]
    exact entered_types (d := row) (g := next row entry) rfl rfl enter bind low out
  have origin : R.order.home f.origin = s :=
    ((reached_inv1 reach.1 reach.2.2.1).2 st (List.mem_of_find?_eq_some hs) f
      (by rw [hfr]; exact List.mem_cons_self)).2.trans (ExitOthers.strand_id hs)
  refine allShare_step hfrom strands id wf (fun t o ne ho _ r reads => ?_)
    (fun t o _ ho g hg => FrozenFrames.step_kept hfrom t o ho g hg) fun g mem => ?_
  · refine (unread r fun x eq => ?_).trans ((row_unread reach hfrom.2.1 run hfr hres ne ho).root r reads)
    subst eq
    have mine : R.order.home f.origin = t := reads
    exact ne (mine.symm.trans origin)
  rw [stack] at mem
  rcases List.mem_cons.mp mem with rfl | hg
  · -- the new activation, at its function's first node
    have outside : StackOrder.ArgumentsOutside (fresh row) args := by
      have passed : StackOrder.ArgumentsOutside (f.origin, (m.counts f.origin).acts) args :=
        StackOrder.arguments row.toRowWhole
      rw [← Machine.afterRow_counts m s store evs] at passed
      exact passed
    obtain ⟨a', G, state, shared⟩ := entry_shares (v := R.val m' (next row entry)) (rt := R.rootTy X.frames m'.store)
      (act := fresh row) (SeqRun.bodyChecks_of_realizes reached.1) at'.body
      (Nat.lt_of_le_of_lt (Nat.zero_le _) (List.getElem?_eq_some_iff.mp at'.atNode).1) wf (by
        intro x t param
        obtain ⟨v, one, two, _⟩ := entry_pair bind.names bind.copies param
        obtain ⟨z, sel, typed⟩ := (row.tailValues rowBoundarySelected ctl).2 x t param v one
        obtain ⟨ts, targets⟩ := sel_targets sel
        have selects := sel_selects targets sel
        have far := outside _ one ts targets
        have away : ∀ x, RowShares.selRoot z ≠ .binding (fresh row) x :=
          of_points (Z := fun r => ∀ x, r ≠ .binding (fresh row) x)
            ⟨fun q hq => outside_root (List.all_eq_true.mp far.1 q hq),
              fun q hq => outside_root (List.all_eq_true.mp far.2 q hq)⟩ (.inl selects)
        refine ⟨v, z, ?_, ?_, sel, ?_⟩
        · rw [stored]
          exact bind.lookup one
        · rw [stored]
          exact bind.lookup two
        · exact (arg_moved ((types _ away).trans (passed_type (d := row) hfr ctl one targets selects))
            (unread _ away)).trans typed) (by
        rw [stored]
        exact keys_apart (d := row) ctl bind outside)
    exact ⟨fn, 0, b, a', G, enter, at'.body, state, shared⟩
  · -- a frame that goes on waiting
    refine waiting_lands hfrom hfr own stack hg hg wf ?_
    have lt := low g hg
    have own_ : ∀ n x, Root.binding g.act n ≠ .binding (fresh row) x := fun n x eq => by
      rw [(Root.binding.inj eq).1] at lt
      exact Nat.lt_irrefl _ lt
    have mem' : g ∈ st.frames := by rw [hfr]; exact List.mem_cons_of_mem _ hg
    have away : ∀ r, Named R store g r → ∀ x, r ≠ .binding (fresh row) x := by
      rintro r named x rfl
      have acc := (named_at reach live hs mem' (named_back live shares hs hfr after hg named)).1
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt acc.le lt)
    refine Keeps.kept reach after.ranges (.of_same fun n => unread _ (own_ n)) (.of_all fun x => unread _ fun _ eq => by cases eq)
      (fun r _ named => unread r (away r named))
      (fun r named _ => (types r (away r named)).trans ?_) (after.keeps g hg)
    have kept : R.rootTy callers store = R.rootTy callers m.store := row_types (d := row) hfr fun _ hx => hx
    have whole : R.rootTy st.frames store = R.rootTy st.frames m.store :=
      RowShares.boundary_types row.toRowContext.toInput (quiet (d := row) ctl) row.finalBoundary
    rw [kept, whole]
    exact shorter_types reach run hfr at'.point at'.body hg (named_back live shares hs hfr after hg named)

end TailSteps
end Kernel
