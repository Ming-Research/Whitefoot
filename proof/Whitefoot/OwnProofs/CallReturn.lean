module

public import Whitefoot.OwnProofs.CallWaits
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.StatementBindingsTyped
public import Whitefoot.OwnProofs.StepObligations

/-!
# Part L4, block F, part 3 (#930): the stack a call or a return leaves

A call installs its callee above the caller, and the older frames keep their
agreement (`SeqRun.StepFrom.callBelow`). Here too are the facts about a
frame above unchanged older ones that the return's proof in `ReturnStep.lean`
and a creation's share: `BelowView.suspended`, `BelowView.pendingHeld` and
`localWriteBelow`.
-/

@[expose] public section


namespace Kernel

open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)

variable {C P Ty : Type}

/-! ## Installing the new stack and changing the valuation -/

/-- Strand `s` runs with the frames `frames` and owes no release. -/
def Installed (m : Machine P) (s : StrandId) (frames : List (Frame P)) : Prop :=
  m.record = true ∧ ∃ x, m.strand? s = some x ∧ x.pending = [] ∧ x.mode = .run ∧ x.frames = frames

private theorem found_of_strands {m n : Machine P} {s : StrandId} {st : Strand P}
    (same : n.strands = m.strands) (found : m.strand? s = some st) : n.strand? s = some st := by
  unfold Machine.strand? at found ⊢
  rw [same]
  exact found

private theorem installed_step {m : Machine P} {s : StrandId} {st : Strand P} (frames : List (Frame P))
    (eff : List Effect) (found : m.strand? s = some st) (id : st.id = s) (hp : st.pending = [])
    (hm : st.mode = .run) (hr : m.record = true) :
    Installed (commit (m.setStrand { st with steps := st.steps + 1, frames }) eff) s frames := by
  refine ⟨hr, { st with steps := st.steps + 1, frames }, ?_, hp, hm, rfl⟩
  rw [ExitOthers.commit_strand?]
  exact FrameStep.strand?_setStrand_self m (y := st) id found

theorem emit_trace_store (m : Machine P) (store : Store) (s : StrandId) (ks : List EvKind) :
    (({ m with store } : Machine P).emit s ks).trace = (m.emit s ks).trace := by
  simp only [Machine.emit]
  split <;> rfl

section
variable [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f g : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent}

theorem Installed.agree {frames : List (Frame P)} (hi : Installed m' s frames)
    (others : m'.ended = none → ∀ t y, t ≠ s → m'.strand? t = some y →
      R.StackAgrees m' y.awaited (pendingPlaces y.pending) y.frames)
    (ha : R.StackAgrees m' [] [] frames) : R.AllAgree m' := by
  obtain ⟨hr, x, found, hp, mode, hx⟩ := hi
  refine ⟨hr, fun live t y hy => ?_⟩
  by_cases same : t = s
  · subst t
    obtain rfl := Option.some.inj (hy.symm.trans found)
    rw [Strand.awaited_run mode, hp, hx]
    exact ha
  · exact others live t y same hy

omit [Code C P] in
/-- The places a waiting frame keeps ready read only bindings of that
frame and of the frames below it. -/
theorem BelowView.pendingHeld {x y : Machine P} {n : Nat} (view : BelowView R.order.rank n x.store y.store)
    {g above : Frame P} {rest : List (Frame P)} {holes : List Place}
    (hs : ∀ w ∈ g :: rest, R.order.rank w.act < n)
    (old : R.PendingHeld x g rest holes above) : R.PendingHeld y g rest holes above := by
  obtain ⟨⟨fn, j, b, a, hn, hb, hu, apart⟩, typed, distinct⟩ := old
  refine ⟨⟨fn, j, b, a, hn, hb, hu, fun w hw hvalid q hq => ?_⟩, fun i d hd => ?_, distinct⟩
  · rw [view.root _ (show RootBelow R.order.rank n (.binding g.act w.name) from hs g List.mem_cons_self)] at hq
    exact apart w hw hvalid q hq
  · obtain ⟨fa, b', t, h1, h2, h3, h4⟩ := typed i d hd
    exact ⟨fa, b', t, h1, h2, h3, (view.pendingPosition_frames (R := R) (List.cons_ne_nil _ _) R.order.first hs d t).trans h4⟩

/-- A changed point on the frame above a waiting stack preserves its
call link when it stays in the same function. The link reads only its entry writes.
A local result can leave the list of pending sites at the same time. -/
theorem BelowView.suspended {x y : Machine P} {n : Nat}
    {before after : List (Frame P)} (view : BelowView R.order.rank n x.store y.store)
    (hr : EarlierRefs R.order.rank n x.store) (hk : KeysBelow R.order.rank n x.store)
    (ht : ∀ r, RootBelow R.order.rank n r → R.rootTy after y.store r = R.rootTy before x.store r)
    (hv : KeepsHeldValid R.order.rank n x.store x.trace y.trace)
    (hw : rangesWellFormed y.store = true)
    {above next : Frame P} {holes : List Place}
    {extra : List Place} (outside : BelowView.Outside R.order.rank n extra)
    (writes : ∀ b : Body Ty, writeEntryPlaces y.store b above.act = writeEntryPlaces x.store b above.act)
    (hs : ∀ z ∈ fs, R.order.rank z.act < n)
    (hact : next.act = above.act) (hd : next.dests = above.dests)
    (hfn : R.nodeOf.functionAt next.point = R.nodeOf.functionAt above.point)
    (old : (R.valuedAt m).SuspendedAgree x before (extra ++ holes) above fs) :
    (R.valuedAt m).SuspendedAgree y after holes next fs := by
  induction fs generalizing above next holes with
  | nil => trivial
  | cons z zs ih =>
    rw [SeqRun.SuspendedAgree] at old ⊢
    rw [hd]
    rw [List.append_assoc] at old
    obtain ⟨⟨fn, j, b, a, hn, hb, hu, hf⟩, ⟨fg, k, fa, hg, hab, hwait⟩,
      ⟨⟨fn', j', b', a', hn', hb', hu', apart⟩, typed, distinct⟩, tail⟩ := old
    have hz := hs z List.mem_cons_self
    refine ⟨⟨fn, j, b, a, hn, hb, hu, ?_⟩, ?_, ⟨⟨fn', j', b', a', hn', hb', hu', ?_⟩, ?_, by rw [hd]; exact distinct⟩, ?_⟩
    · exact view.frame hz hr ht hk outside hv hw hf
    · refine ⟨fg, k, fa, hg, hfn.trans hab, ?_⟩
      rw [hact, hd]
      exact view.waits hz writes hwait
    · intro w hw hvalid q hq
      rw [view.root _ (show RootBelow R.order.rank n (.binding z.act w.name) from hz)] at hq
      have c := apart w hw hvalid q hq
      simp only [List.all_append, Bool.and_eq_true] at c ⊢
      exact c.2
    · intro i d hdm
      rw [hd] at hdm
      obtain ⟨fa2, b2, t2, h1, h2, h3, h4⟩ := typed i d hdm
      refine ⟨fa2, b2, t2, hfn.trans h1, h2, h3, ?_⟩
      exact (view.pendingPosition_frames (R := R) (frames := z :: zs) (List.cons_ne_nil _ _) R.order.first hs d t2).trans h4
    · exact ih (view.writes hz) (fun w hw => hs w (List.mem_cons_of_mem _ hw)) rfl rfl rfl tail

/-- A call's new head has a node even if its first row gets stuck.
The incoming edge supplies the witness before judging that row. -/
theorem SeqRun.StepFrom.entryNode {fn : Nat} {b : Body Ty}
    (h : R.StepFrom m s st m') (hi : Installed m' s (f :: fs)) (hend : m'.ended = none)
    (hn : R.nodeOf f.point = some (fn, 0)) (hb : R.prog[fn]? = some b) :
    0 < b.nodes.length := by
  obtain ⟨_, x, hs, hp, hm, hf⟩ := hi
  exact h.entryNodes hend hs hp hm hf hn hb

/-- An activation that waits before and after the step keeps its entire
valuation. -/
theorem SeqRun.StepFrom.waitingVal (h : R.StepFrom m s st m') {x0 : Frame P}
    {rest : List (Frame P)} (hs0 : st.frames = x0 :: rest)
    (hi : Installed m' s (f :: fs)) {x y : Frame P} (hx : x ∈ rest)
    (hy : y ∈ fs) (ha : y.act = x.act) : R.val m' y = R.val m x := by
  obtain ⟨_, t, hs, _, _, hf⟩ := hi
  exact (capturesKept_step m m' s h.carries s s st t x y h.1.2.2.1 h.goes
    h.2.2.1 (by rw [hs0]; exact List.mem_cons_of_mem _ hx) hs ha).2.2 x0 rest f fs hs0 hx hf hy

/-- A call leaves its caller waiting at the resume node, whose valuation
carries the captured symbols the caller's valid references at that node
name, from the calling frame's valuation before the step. -/
theorem SeqRun.StepFrom.resumeCarried (h : R.StepFrom m s st m')
    (hs : st.frames = f :: fs) {callee g : Frame P} (hi : Installed m' s (callee :: g :: fs))
    (ha : g.act = f.act) {fn k : Nat} {b : Body Ty} {u : AState Ty}
    (hk : R.nodeOf g.point = some (fn, k)) (hb : R.prog[fn]? = some b)
    (hu : R.stateAt fn k = some u) :
    CapturesCarried R.tc (reboundAt b k) u (R.val m f) (R.val m' g) m'.store g.act := by
  obtain ⟨_, t, hst, _, _, hf⟩ := hi
  exact ((capturesKept_step m m' s h.carries s s st t f g h.1.2.2.1 h.goes
    h.2.2.1 (by rw [hs]; exact List.mem_cons_self) hst ha).2.1 fs callee (g :: fs) hs hf
    List.mem_cons_self fn k b u hk hb (Realized.ins_of_stateAt hb hu)).1

theorem SeqRun.StepFrom.callPlaced {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    Installed m' s ({ point := entry, act, dests, origin := f.origin } :: { f with point := resume } :: fs) ∧
      m'.store = bindArgs store act args ∧ m'.trace = (row.emit st.id (bindEvents act args)).trace := by
  have hrec := afterRow_record h.2.1.1 st.id store evs
  obtain ⟨hst, _, hstr⟩ := afterRow_state m st.id store evs
  obtain ⟨n, e, hc, rfl⟩ := h.control hp hm hs hr
  simp only [applyControl] at hc
  cases hc
  refine ⟨installed_step _ _ (found_of_strands ?_ h.2.2.1) h.strandId hp hm ?_, ?_, ?_⟩
  · simp only [Machine.setCounts, Machine.emit_strands, hstr]
  · simp only [Machine.setCounts, Machine.emit, hrec, ↓reduceIte]
  · simp only [commit, Machine.setStrand, Machine.setCounts, Machine.emit, hrec, ↓reduceIte, hst]
  · exact emit_trace_store _ _ _ _

/-- The call installs its callee above the caller at the saved resume
point. Its only changes to the row's store and trace are argument binding
and the reference binding events. -/
theorem SeqRun.StepFrom.callControl {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    let callee : Frame P := { point := entry, act, dests, origin := f.origin }
    let frames := callee :: { f with point := resume } :: fs
    Installed m' s frames ∧ m'.store = bindArgs store act args ∧
      m'.trace = (row.emit st.id (bindEvents act args)).trace ∧
      ∃ x, m'.strand? s = some x ∧ x.frames = frames := by
  intro row act callee frames
  obtain ⟨placed, stored, traced⟩ := h.callPlaced hp hm hs hr
  obtain ⟨_, x, found, _, _, same⟩ := id placed
  exact ⟨placed, stored, traced, x, found, same⟩

/-- A call changes no strand but its own. -/
theorem SeqRun.StepFrom.callOthers {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {t : StrandId} (ne : t ≠ s) : m'.strand? t = m.strand? t := by
  obtain ⟨_, _, hstr⟩ := afterRow_state m st.id store evs
  obtain ⟨n, e, hc, rfl⟩ := h.control hp hm hs hr
  simp only [applyControl] at hc
  cases hc
  rw [ExitOthers.commit_strand?, ExitOthers.strand?_set_of_id (s := s) (by exact h.strandId) ne]
  simp only [Machine.strand?, Machine.setCounts, Machine.emit_strands, hstr]

/-- Recover the checked argument list, independently of the location
that happened to satisfy the control's existential check. -/
theorem UpdatePush.checkedArgs (u : UpdatePush R) :
    u.args.map Prod.fst = ((R.prog[u.fa]?).map Body.boundNames).getD [] ∧
    callArgsMatch u.ctx R.prog (R.val u.before u.caller) u.store u.caller.act
      u.input u.node.evs u.events (.call u.callee.point u.args [u.dest] u.resume) = true := by
  obtain ⟨c, a, node, here, acts, leaves⟩ := stepRealizes_ok
    (u.step.realizesRow u.pending u.mode u.frames u.result u.point)
  simp only [u.lookup, Option.some.injEq, Prod.mk.injEq] at here
  obtain ⟨rfl, rfl, rfl⟩ := here
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  unfold controlMatches at ctrl
  generalize nodeReleases u.ctx u.input u.node.evs = z at ctrl
  obtain ⟨rels, ends⟩ := z
  simp only [u.last, Bool.and_eq_true] at ctrl
  exact ⟨beq_iff_eq.mp ctrl.2.1.1.2, (stepLeaves_parts leaves).callArgsMatch⟩

/-- The first parameter, saved result and written target have the same
type. The fitting value of parameter zero is the one recorded by the
marked consumption, or the one still present after a copying update. -/
theorem SeqRun.ReachedWith.updateValue {K : Machine P → Prop} (reach : R.ReachedWith K m)
    {fn j fa : Nat} {ctx : Ctx Ty} {input : AState Ty} {node : Node Ty} {body : Body Ty}
    {target : RPlace Ty} {actuals : List (Arg Ty)} {written : List (RPlace Ty)}
    {caller : Frame P} {entry resume : P} {dest : Place} {bindings : List (String × Held)}
    {saved : Store} {events : List RowEvent}
    (lookup : nodeAt? R.tc R.prog R.pr fn j = some (ctx, input, node))
    (last : node.evs.getLast? = some (.update target fa actuals written))
    (declared : R.prog[fa]? = some body)
    (matched : callArgsMatch ctx R.prog (R.val m caller) saved caller.act input node.evs events
      (.call entry bindings [dest] resume) = true) :
    ∃ t name old, ctx.body.placeTy ctx.tc target = some t ∧
      argumentLayoutTyped ctx.tc ctx.body target = true ∧ body.results = [t] ∧
      (body.params[0]?).map (·.2.1) = some t ∧ bindings[0]? = some (name, Held.owned old) ∧
      fitsTy ctx.tc t old = true ∧
      updateMatches ctx (R.val m caller) saved caller.act input
        (stateBeforeLast ctx input node.evs) node.evs events target [dest] old = true := by
  simp only [callArgsMatch, last, paramTys, declared, Option.map_some, Option.getD_some,
    List.length_map, Bool.and_eq_true] at matched
  obtain ⟨t, name, old, param, arg, fit, same⟩ :=
    (checked_update (c := ctx) (val := R.val m caller) (store := saved)
      (act := caller.act) (sa := stateBeforeLast ctx input node.evs) (written := actuals)
      (updateMatches ctx (R.val m caller) saved caller.act input
        (stateBeforeLast ctx input node.evs) node.evs events target [dest])
      (body.params.map (fun x : String × Ty × BindMode => x.2.1)) (bindings.take body.params.length) matched.1.1).2.2
  have positive := (List.getElem?_eq_some_iff.mp param).1
  rw [List.length_map] at positive
  rw [List.getElem?_take_of_lt positive] at arg
  rw [List.getElem?_map] at param
  have types : ctx.body.placeTy ctx.tc target = some t ∧
      argumentLayoutTyped ctx.tc ctx.body target = true ∧ body.results = [t] := by
    obtain ⟨b, hb, _, hn, ctxEq⟩ := nodeAt?_some lookup
    have h := typed_last_event reach.1.2.2.2.1 hb hn last
    rw [ctxEq]
    change b.placeTy R.tc target = some t ∧ argumentLayoutTyped R.tc b target = true ∧ _
    cases hp : b.placeTy R.tc target with
    | none => simp [evTyped, declared, hp] at h
    | some v =>
      simp only [evTyped, declared, hp, param, Bool.and_eq_true] at h
      obtain rfl := Option.some.inj (beq_iff_eq.mp h.1.2)
      exact ⟨rfl, h.1.1.1, beq_iff_eq.mp h.1.1.2⟩
  exact ⟨t, name, old, types.1, types.2.1, types.2.2, param, arg, fit, same⟩

/-- The first parameter, saved result and written target have the same
type. The fitting value of parameter zero is the one recorded by the
marked consumption, or the one still present after a copying update. -/
theorem UpdatePush.oldValue (u : UpdatePush R) :
    ∃ t name old, u.ctx.body.placeTy u.ctx.tc u.target = some t ∧
      argumentLayoutTyped u.ctx.tc u.ctx.body u.target = true ∧ u.body.results = [t] ∧
      (u.body.params[0]?).map (·.2.1) = some t ∧ u.args[0]? = some (name, Held.owned old) ∧
      fitsTy u.ctx.tc t old = true ∧
      updateMatches u.ctx (R.val u.before u.caller) u.store u.caller.act u.input
        (stateBeforeLast u.ctx u.input u.node.evs) u.node.evs u.events u.target [u.dest] old = true := by
  exact u.step.1.updateValue u.lookup u.last u.declared u.checkedArgs.2

/-- The place an update writes last is apart from each place an entry `r` of its
function's row may write through the argument it is passed. The call compared the two at the boundary before
the update: taking a value compares the whole argument, copying one compares
only the storage the write selects. Sharing at later boundaries alone would
lose a holder invalidated by this very event. -/
theorem RowDone.updateApart (d : RowDone C P Ty) {p : RPlace Ty} {fa : Nat}
    {actuals : List (Arg Ty)} {ws : List (RPlace Ty)} {cb : Body Ty} {args : List (String × Held)}
    {dest w : Place} {old : Owned} {r : RowEntry} {i : Nat} {q : RPlace Ty} {v : Held}
    (last : d.node.evs.getLast? = some (.update p fa actuals ws)) (body : d.R.prog[fa]? = some cb)
    (call : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args actuals 1)
    (hr : r ∈ cb.row) (cat : r.cat = .writes)
    (a : RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb actuals 1 r i q v)
    (written : w ∈ heldRowPlaces r.path (some v)) (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true) :
    dest.overlaps w = false := by
  obtain ⟨G, now, prior, _, cut, good, shared, facts, _⟩ := d.sharedBeforeLast last
  have ready := updateReady (accepted_last_event d.reached.1.1 d.toRowWhole.nodeAtNode last)
  obtain ⟨l, hl, target, includes, left⟩ := CallAccess.selectedTarget (d := d.toRowContext) (old := old)
    (split_last last) cut good shared ready pending
    (d.pendingUnfrozen (by rw [pending]; exact List.mem_singleton_self _)) selected matched
  have wf := RowBinding.boundary_ranges (d := d.toRowContext.toInput) cut
  have plain := d.pendingUnfrozen (by rw [pending]; exact List.mem_singleton_self dest)
  cases side : w.root.isFrozen with
  | true =>
    refine ov_overlaps_of_root fun eq => ?_
    rw [← eq, plain] at side
    cases side
  | false =>
  have formed := call.rowBefore (d := d) (e := .update p fa actuals ws) last (fa := fa) (ws := ws) rfl body cut
    _ _ _ _ a
  have entry := a.substituted hr
  rw [cat] at entry
  obtain ⟨_, _, apart, _, _, _, _, compared, _⟩ := d.reached.1
  unfold refArgsApart at compared
  obtain ⟨ha, checked⟩ := checkedLast apart compared d.toRowWhole.nodeAtNode last
  simp only [Ev.calledRow, body, Option.map_some, Bool.and_eq_true] at checked
  cases take : targetConsumed d.context p with
  | true =>
    obtain ⟨z, hz, rfl⟩ := heldRowPlaces_target written
    obtain ⟨x, hx, sibs, located⟩ := a.baseOperand call good shared wf formed
    obtain ⟨l', hl', right⟩ := located ((RowComparison.row_side hx sibs written).symm.trans side)
    have targets : v.targets = some x.places := by
      cases v <;> simp [Held.sel?] at hx <;> subst x <;> rfl
    rw [targets, Option.getD_some] at hz
    have sep := Kernel.consumedApart ha take (List.mem_of_getElem? a.actual) hl hl'
    exact ov_apart_of_covers (ov_unfrozen plain (((RowComparison.compare facts left right).2.2 sep).1 dest includes z hz))
      (ov_covers_refl _) (ov_covers_below z _)
  | false =>
    obtain ⟨l', hl', x, hx, right⟩ := a.operand call good shared wf formed written side
    have h := checked.1.2
    simp only [copyTargetApart, Bool.or_eq_true] at h
    have cmp := List.all_eq_true.mp (List.all_eq_true.mp (h.resolve_left (by simp [take])) l hl)
      (i, .writes, r.path.subst q) entry
    simp only [show (RowCat.writes != .writes) = false from rfl, Bool.false_or] at cmp
    have sep : overlapsLoc d.context.tc d.context.proves l (l'.extend (r.path.steps.map RowStep.toStepR)) =
        false := by
      simpa using List.all_eq_true.mp cmp _ (by
        rw [RowComparison.resolve_row_subst]
        exact List.mem_map_of_mem hl')
    exact ov_unfrozen plain (((RowComparison.compare facts left right).2.2 sep).1 dest includes w hx)

/-- Strict separation at each update push (`RowDone.updateApart`). -/
theorem updateEntryApart : UpdateEntryApart := by
  intro C P Ty _ _ R u
  have selected := u.selected
  obtain ⟨names, matched⟩ := u.checkedArgs
  obtain ⟨b, hb, hin, hn, ctx⟩ := nodeAt?_some u.lookup
  change u.ctx = ctxAt R.tc (R.pr u.fn) b u.j at ctx
  have ha := Realized.stateAt_of (R := R) hb hin
  obtain ⟨_, _, old, _, _, _, _, _, _, valid⟩ := u.oldValue
  rw [ctx] at matched selected valid
  obtain ⟨cb, hcb, sub, bind, _, call⟩ := u.step.checkedEntry u.pending u.mode u.frames u.result
    hb hn ha u.last (fa := u.fa) (ws := u.written) rfl names matched
  obtain rfl := Option.some.inj (hcb.symm.trans u.declared)
  obtain ⟨_, store, _, x, sx, fx⟩ := u.step.callControl u.pending u.mode u.frames u.result
  obtain ⟨y, sy, fy⟩ := u.pushed
  obtain rfl := Option.some.inj (sy.symm.trans sx)
  have act := congrArg Frame.act (List.cons.inj (fy.symm.trans fx)).1
  obtain ⟨node, hn', _, ctrl, _⟩ :=
    u.step.realizedNode u.pending u.mode u.frames u.result u.point hb ha
  obtain rfl := Option.some.inj (hn'.symm.trans hn)
  obtain ⟨k, _, _, _, _, edge, _⟩ := callEdge (R := R) (m := u.before) (f := u.caller) hn ctrl
  obtain ⟨_, out, _⟩ := u.step.1.edgeStates hb hn ha u.last edge
  let row := u.step.callContext u.pending u.mode u.frames u.result u.point hb hn ha out
  refine List.all_eq_true.mpr fun w hw => ?_
  rw [store, act] at hw
  have params := (row.reached.comparedRows hb hn ha u.last hcb sub).1
  have attr := row.reached.attributedWrites hb hn ha u.last sub
  obtain ⟨_, _, _, _, _, mem, cat, sel, written, _⟩ := call.writeActual bind params attr hw
  have apart := row.updateApart (old := old) u.last hcb call mem cat sel.toRowActual written rfl selected valid
  simpa [apartFromDest] using apart

/-- After a call each root outside the new activation has the type it had
after the row. The new activation holds no reference in a statement binding,
so it types no state, and the older frames' bindings are as they were. -/
theorem SeqRun.StepFrom.callTypes {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {cb : Body Ty} (hfn : R.nodeOf f.point = some (fn, j))
    (hk : R.nodeOf resume = some (fn, k)) (hen : R.nodeOf entry = some (fa, 0))
    (hcb : R.prog[fa]? = some cb) (names : args.map Prod.fst = cb.boundNames) :
    let act : ActId := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts)
    let callee : Frame P := { point := entry, act, dests, origin := f.origin }
    ∀ r, (∀ x, r ≠ .binding act x) →
      R.rootTy (callee :: { f with point := resume } :: fs) (bindArgs store act args) r =
        R.rootTy st.frames store r := by
  intro act callee r out
  have low : R.rootTy ({ f with point := resume } :: fs) = R.rootTy st.frames := by
    rw [hs]
    exact stackRootTy_point (prog := R.prog) hfn hk
  have older := (h.rowBound hp hm hs hr).2
  have same : R.rootTy st.frames (bindArgs store act args) r = R.rootTy st.frames store r :=
    (BelowView.bind (rank := R.order.rank) store act args).rootTy_eq (R := R) older r
  rw [← same, ← low]
  cases r with
  | binding a x =>
    have hne : act ≠ a := by
      intro he
      exact out x (by rw [he])
    simp [SeqRun.rootTy, stackRootTy, callee, hne]
  | state o =>
    have fresh := StatementBindings.fresh_entry (R := R) (t := bindArgs store act args) (c := callee) h.1 rfl
      (h.callFresh hp hm hs hr).2.1 ⟨fa, hen, by rw [hcb]; exact names⟩ rfl rfl
    have none : (cb.atomicBinders.find? fun x =>
        (bindArgs store act args).root? (.binding act x) == some (.ref ⟨.state o, []⟩)) = none := by
      apply List.find?_eq_none.mpr
      intro x hx held
      exact fresh fa 0 cb hen hcb x hx _ _ (beq_iff_eq.mp held)
    simp only [SeqRun.rootTy, stackRootTy, List.findSome?_cons, callee, hen, hcb, Option.bind_some, none,
      Option.bind_none]
  | _ => rfl

/-- Transport frozen positions through the change of the caller's point
and the installation of the new top frame. -/
theorem SeqRun.StepFrom.calleePositions {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {cb : Body Ty}
    (hfn : R.nodeOf f.point = some (fn, j))
    (hk : R.nodeOf resume = some (fn, k)) (hen : R.nodeOf entry = some (fa, 0))
    (hcb : R.prog[fa]? = some cb)
    {support : String → Held → Prop}
    (values : ArgumentValues R.tc store (R.rootTy st.frames store) cb args support)
    (positions : ArgumentPositions R.tc store (R.rootTy st.frames store) cb args) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    let g : Frame P := { point := entry, act, dests, origin := f.origin }
    EntryBindings cb store act args →
      EntriesTyped.FramePositions R.tc m'.store (R.rootTy (g :: { f with point := resume } :: fs) m'.store)
        cb act (entryState cb) := by
  intro row act g bind
  obtain ⟨_, stored, _⟩ := h.callControl hp hm hs hr
  rw [stored]
  exact bind.framePositions values positions (h.callTypes hp hm hs hr hfn hk hen hcb bind.names)

theorem SeqRun.StepFrom.calleeBindings {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {cb : Body Ty}
    (hfn : R.nodeOf f.point = some (fn, j))
    (hk : R.nodeOf resume = some (fn, k)) (hen : R.nodeOf entry = some (fa, 0))
    (hcb : R.prog[fa]? = some cb)
    {support : String → Held → Prop}
    (values : ArgumentValues R.tc store (R.rootTy st.frames store) cb args support)
    (positions : ArgumentPositions R.tc store (R.rootTy st.frames store) cb args) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    let g : Frame P := { point := entry, act, dests, origin := f.origin }
    EntryBindings cb store act args →
      EntriesTyped.FrameBindings R.tc m'.store (R.rootTy (g :: { f with point := resume } :: fs) m'.store)
        cb act (entryState cb) := by
  intro row act g bind
  exact (h.calleePositions hp hm hs hr hfn hk hen hcb values positions bind).bindings

/-- Install the actuals and their entry copies in the fresh frame. The
resume edge supplies the range invariant on the store left by the row.
The callee's first node may also be a loop header. -/
theorem SeqRun.StepFrom.calleeFrame {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hend : m'.ended = none)
    {fn j k fa : Nat} {b cb : Body Ty} {u : AState Ty}
    (hfn : R.nodeOf f.point = some (fn, j))
    (hk : R.nodeOf resume = some (fn, k)) (hen : R.nodeOf entry = some (fa, 0))
    (hcb : R.prog[fa]? = some cb) (names : args.map Prod.fst = cb.boundNames)
    (hag : frameAgrees R.lent R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] u = true)
    (hv : ArgumentValues R.tc store (R.rootTy st.frames store) cb args (LiveSupport R.lent store)) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    let g : Frame P := { point := entry, act, dests, origin := f.origin }
    EntryBindings cb store act args → BasesOutside cb act args →
    rowsApartHeld (bindArgs store act args) cb act = true →
    R.FrameAgreesAt m' (g :: { f with point := resume } :: fs) g [] [] := by
  intro row act g hbind hout hap
  obtain ⟨hi, hst, htr, _⟩ := h.callControl hp hm hs hr
  have hnode := h.entryNode hi hend hen hcb
  apply h.1.atEntry (f := g) hen hcb hnode
  have ha := (h.callFresh hp hm hs hr).1
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hag
  have hw : rangesWellFormed store = true := hag.1.2.2.2
  rw [hst, htr]
  refine hbind.agree ha hv hout hw ?_ hap row st.id (afterRow_record h.2.1.1 _ _ _) _
  exact h.callTypes hp hm hs hr hfn hk hen hcb names

/-- The first waiting frame has changed its point, and agrees at its
resume node in the valuation it has after the step. All the older frames
keep their points as well as their valuations. -/
theorem SeqRun.StepFrom.callVal (h : R.StepFrom m s st m')
    (hs : st.frames = f :: fs) {fn k : Nat} {b : Body Ty} {a : AState Ty}
    (hk : R.nodeOf g.point = some (fn, k)) (hb : R.prog[fn]? = some b)
    (hu : R.stateAt fn k = some a) (callee : Frame P)
    (hi : Installed m' s (callee :: g :: fs))
    (others : m'.ended = none → ∀ t y, t ≠ s → m'.strand? t = some y →
      R.StackAgrees m' y.awaited (pendingPlaces y.pending) y.frames)
    (head : R.FrameAgreesAt m' (callee :: g :: fs) callee [] [])
    (caller : frameAgrees R.lent R.tc (R.val m' g) m'.store m'.trace (R.rootTy (callee :: g :: fs) m'.store)
      b g.act callee.dests [] a = true)
    (waits : R.WaitsHeldAt m' g callee) (pending : R.PendingHeld m' g fs callee.dests callee)
    (older : (R.valuedAt m).SuspendedAgree m' (callee :: g :: fs) callee.dests g fs) :
    R.AllAgree m' := by
  have hrest : ∀ x ∈ fs, R.val m' x = R.val m x := by
    intro x hx
    exact h.waitingVal hs hi hx (List.mem_cons_of_mem _ hx) rfl
  apply Installed.agree hi others
  refine ⟨head, ⟨fn, k, b, a, hk, hb, hu, caller⟩, waits, pending, ?_⟩
  exact (SeqRun.suspendedAgree_valuedAt (R := R) (m := m) (x := m') (y := m')
    (frames := callee :: g :: fs) rfl rfl callee.dests g fs hrest).mp older

/-- Once the callee and its link to the caller are established, the
argument fold preserves agreement all the way down the old stack.
Only the caller's point changes. Its result and every older pending
result remain exempt at exactly the same places as after the row. -/
theorem SeqRun.StepFrom.callBelow {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hw : SuspendedFramesAgree)
    (hothers : OtherStrandsAgree) (hedge : EdgeKeepsAgreement)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j k fa : Nat} {b : Body Ty} {node : Node Ty} {o u : AState Ty}
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hed : k ∈ node.succ ∨ node.back = some k)
    (ho : R.outAt fn j = some o)
    (hk : R.nodeOf resume = some (fn, k)) (hu : R.stateAt fn k = some u)
    (hen : R.nodeOf entry = some (fa, 0)) {cb : Body Ty} (hcb : R.prog[fa]? = some cb)
    (names : args.map Prod.fst = cb.boundNames)
    (hag : frameAgrees R.lent R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] o = true) :
    let row := m.afterRow st.id store evs
    let act : ActId := (f.origin, (row.counts f.origin).acts)
    let callee : Frame P := { point := entry, act, dests, origin := f.origin }
    R.FrameAgreesAt m' (callee :: { f with point := resume } :: fs) callee [] [] →
    waitsHeld R.tc R.prog R.pr (bindArgs store act args) fn k f.act fa act dests = true →
    R.PendingHeld m' { f with point := resume } fs dests callee →
    R.AllAgree m' := by
  intro row act callee head waits pending
  let caller := { f with point := resume }
  let frames := callee :: caller :: fs
  obtain ⟨hi, hst, htr, _⟩ := h.callControl hp hm hs hr
  obtain ⟨hpost, hlt⟩ := h.rowBound hp hm hs hr
  have hrow : row.store = store := (afterRow_state m st.id store evs).1
  have view : BelowView R.order.rank (R.order.rank act) row.store m'.store := by
    rw [hrow, hst]
    exact BelowView.bind (rank := R.order.rank) store act args
  have href : EarlierRefs R.order.rank (R.order.rank act) row.store := by rw [hrow]; exact hpost _
  have keys : KeysBelow R.order.rank (R.order.rank act) row.store := by
    rw [hrow]
    exact keysAfterRow h.1 (h.running hp hm hs) hr _
  have ht : ∀ r, RootBelow R.order.rank (R.order.rank act) r → R.rootTy frames m'.store r =
    R.rootTy st.frames row.store r := by
    rw [hrow, hst]
    exact fun r hroot => h.callTypes hp hm hs hr hfn hk hen hcb names r (RootBelow.outside hroot)
  have hv : KeepsHeldValid R.order.rank (R.order.rank act) row.store row.trace m'.trace := by
    rw [htr]
    exact fun r _ _ _ _ _ hv => bindEvents_valid row st.id act args r
      (afterRow_record h.2.1.1 _ _ _) (.inl hv)
  have ranges : rangesWellFormed m'.store = true := by
    obtain ⟨_, _, _, _, _, _, _, hf⟩ := head
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hf
    exact hf.1.2.2.2
  have hfa : R.order.rank f.act < R.order.rank act := hlt f (by rw [hs]; exact List.mem_cons_self)
  have hfs : ∀ z ∈ fs, R.order.rank z.act < R.order.rank act := by
    intro z hz
    exact hlt z (by rw [hs]; exact List.mem_cons_of_mem _ hz)
  have carried := h.resumeCarried (g := caller) hs hi rfl hk hb hu
  have others : m'.ended = none → ∀ t y, t ≠ s → m'.strand? t = some y →
      R.StackAgrees m' y.awaited (pendingPlaces y.pending) y.frames := by
    intro live t y ne found
    rw [h.callOthers hp hm hs hr ne] at found
    exact (hothers C P Ty R m m' s t st y h live ne found).2
  apply h.callVal (g := caller) hs hk hb hu callee hi others head
  · apply hedge C P Ty R fn j k b node o u (R.val m f) (R.val m' caller) m'.store m'.trace
      (R.rootTy frames m'.store) f.act dests [] h.1.1.1 h.1.1.2.1 hb hn hed ho hu carried
    apply view.frame hfa href ht keys (BelowView.noChange _) hv ranges
    rw [hrow]
    exact hag
  · refine ⟨fn, k, fa, hk, (by change R.nodeOf.functionAt entry = some fa; simp [NodeMap.functionAt, hen]), ?_⟩
    rw [hst]
    exact waits
  · exact pending
  · refine view.suspended (R := R) href keys ht hv ranges (above := f) (BelowView.noChange _)
      (view.writes hfa) hfs rfl rfl ?_
      (h.waitingAfterRow hw hp hm hs hr)
    change R.nodeOf.functionAt resume = R.nodeOf.functionAt f.point
    simp [NodeMap.functionAt, hk, hfn]


omit [Code C P] [DecidableEq Ty] in
/-- The result and the entry copies have different names, so a local commit
preserves the source of entry writes. -/
private theorem localWrites (u : Store) (act : ActId) (name : String) (v : Owned)
    (user : machineName name = false) (b : Body Ty) :
    writeEntryPlaces (u.setRoot (.binding act name) (some (.owned v))) b act =
      writeEntryPlaces u b act := by
  have same (x : String) (hx : machineName x = true) :
      (u.setRoot (.binding act name) (some (.owned v))).root? (.binding act x) =
        u.root? (.binding act x) := by
    apply Store.root?_setRoot_other
    intro eq
    cases eq
    simp [user] at hx
  have entry (x : String) := same _ (Creation.entry_machine x)
  unfold writeEntryPlaces
  apply congrArg (fun k : RowEntry → List Place => b.row.flatMap k)
  funext e
  simp only [entry]

omit [Code C P] [DecidableEq Ty] in
theorem EarlierRefs.writeValid {rank : ActId → Nat} {n : Nat} {u : Store} {tr : History} {d : Place}
    (hr : EarlierRefs rank n u) (hk : KeysBelow rank n u) (hd : ¬RootBelow rank n d.root)
    (view : BelowView rank n u m'.store)
    (recorded : ∀ r w ts, m'.store.root? r = some w → w.targets = some ts →
      ∃ i, lastBind m'.trace r = some (i, ts, w.support))
    (s a : StrandId) (ht : m'.trace = tr.push ⟨s, Creation.written d, a, false⟩) :
    KeepsHeldValid rank n u tr m'.trace := by
  intro r below w ts hw targets valid
  obtain ⟨i, last⟩ := recorded r w ts ((view.root r below).trans hw) targets
  rw [ht] at last ⊢
  simp only [Creation.last_push, Creation.written] at last
  have bound := (selection_targets targets).mp (hr _ (ov_root?_mem hw) below)
  have other (q : Place) (hq : RootBelow rank n q.root) : q.root ≠ d.root := by
    intro eq
    exact hd (eq ▸ hq)
  exact Creation.write_valid last valid (fun q hq => .inl (other q (bound.1 q hq)))
    (fun q hq => other q (bound.2 q hq)) (fun q hq => other q (hk r w below hw q hq)) s a

omit [Code C P] [DecidableEq Ty] in
theorem resultTrace {ended : Machine P} {d : Place}
    (recOn : ended.record = true)
    (trace : m'.trace = (ended.emit s [.access { kind := .write, place := d }]).trace) :
    m'.trace = ended.trace.push ⟨s, Creation.written d, ended.originOf s, false⟩ := by
  rw [trace]
  change (ended.emit s [Creation.written d]).trace = _
  simp only [Machine.emit, recOn, ↓reduceIte, List.map_cons, List.map_nil, history_cons]
  simp

/-- An owned value written to a declared binding of the frame `above` leaves
every older frame in agreement, and discharges the place `d` it is written to
where the step left that pending (`extra`). None of them can refer into
`above`, even through a range base or a key set, so an exemption at `d` covers
nothing they read. The handle a creation writes and a joined strand's result
both end this way. -/
theorem localWriteBelow {x y : Machine P} {frames : List (Frame P)} {above : Frame P}
    {name : String} {v : Owned} {d : Place} {a : StrandId} {extra : List Place} (under : ∀ q ∈ extra, q = d)
    (root : d.root = .binding above.act name) (user : machineName name = false)
    (stored : y.store = x.store.setRoot (.binding above.act name) (some (.owned v)))
    (trace : y.trace = x.trace.push ⟨s, Creation.written d, a, false⟩)
    (earlier : EarlierRefs R.order.rank (R.order.rank above.act) x.store)
      (keys : KeysBelow R.order.rank (R.order.rank above.act) x.store)
    (recorded : ∀ r w ts, y.store.root? r = some w → w.targets = some ts →
      ∃ i, lastBind y.trace r = some (i, ts, w.support))
    (ranges : rangesWellFormed x.store = true)
    (types : R.rootTy frames y.store = R.rootTy frames x.store)
    (older : ∀ z ∈ fs, R.order.rank z.act < R.order.rank above.act)
    (old : (R.valuedAt m).SuspendedAgree x frames extra above fs) :
    (R.valuedAt m).SuspendedAgree y frames [] above fs := by
  have view : BelowView R.order.rank (R.order.rank above.act) x.store y.store := by
    rw [stored]
    exact BelowView.commit _ _ _ _
  have away : ¬RootBelow R.order.rank (R.order.rank above.act) d.root := by
    rw [root]
    exact Nat.lt_irrefl _
  have valid : KeepsHeldValid R.order.rank (R.order.rank above.act) x.store x.trace y.trace :=
    earlier.writeValid keys away view recorded s a trace
  have outside : BelowView.Outside R.order.rank (R.order.rank above.act) extra := by
    intro p mem
    obtain rfl := under p mem
    exact away
  have formed : rangesWellFormed y.store = true := by
    rw [stored]
    apply List.all_eq_true.mpr
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · rfl
    · exact List.all_eq_true.mp ranges z (List.mem_filter.mp hz).1
  refine view.suspended (R := R) (above := above) (next := above) (extra := extra) (holes := [])
    earlier keys (fun r _ => congrFun types r) valid formed outside ?_ older rfl rfl rfl
    (by rw [List.append_nil]; exact old)
  rw [stored]
  exact localWrites _ _ _ _ user

/-! ## The binding that receives a result -/

omit [Code C P] in
private theorem resultOutput {c : Ctx Ty} {input : AState Ty} {events : List (Ev Ty)}
    {fn : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {names : List String} {name : String}
    (he : events.getLast? = some (.call fn args ws names false)) (mem : name ∈ names) :
    ∃ u, name ∈ (passEvents c input events).1.live ∧ ∀ z ∈ (passEvents c input events).1.holders,
      z.invalid = none → z ∈ (writeEffect c u (wholeOf name)).holders := by
  have binds (a : AState Ty) : ∃ u, name ∈ (callStep c a args ws names).1.live ∧
      ∀ z ∈ (callStep c a args ws names).1.holders, z.invalid = none →
        z ∈ (writeEffect c u (wholeOf name)).holders := by
    unfold callStep
    generalize args.foldl _ (a, ([] : List OwnRejection)) = z
    cases z
    exact Creation.results_bound c mem _
  rw [split_last he]
  unfold passEvents
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact binds _

/-- A binding a call returns to is live where its caller resumes: the call
binds its names last, and the settled pass preserves their liveness. -/
theorem SeqRun.ReachedOver.result_live {now : Prop} {fi j k fn : Nat} {node : Node Ty} {b : Body Ty} {a : AState Ty}
    {names : List String} {name : String} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {K : Machine P → Prop}
    (h : R.ReachedOver now K m) (hb : R.prog[fi]? = some b)
    (hn : b.nodes[j]? = some node) (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fn args ws names false)) (mem : name ∈ names) (ha : R.stateAt fi k = some a) :
    name ∈ a.live := by
  have real := h.1
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  obtain ⟨extra, pass⟩ := Joins.final_pass real.1 real.2.1 hb
  have output := (pass.atNode hj).after
  let o := (Joins.output R.tc (R.pr fi) b extra (analyzeBody R.tc (R.pr fi) b).pass j).1
  have ho : ((analyzeBody R.tc (R.pr fi) b).pass.outs[j]?).bind id = some o := by
    rw [output]
    rfl
  have tr := Joins.edge_transfer pass real.2.1 hb hn hed ho (Realized.ins_of_stateAt hb ha)
  apply (tr.live name).mp
  obtain ⟨_, live, _⟩ : ∃ u, name ∈ o.live ∧ ∀ z ∈ o.holders, z.invalid = none →
      z ∈ (writeEffect (ctxAt R.tc (R.pr fi) b j) u (wholeOf name)).holders := by
    simp only [o, Joins.output, hn, Option.getD_some]
    exact resultOutput he mem
  exact live

/-- Read the destination at the actual successor, including a backedge. -/
theorem SeqRun.ReachedOver.receiver {now : Prop} {fi j k fn : Nat} {node : Node Ty} {b : Body Ty}
    {a : AState Ty} {names : List String} {name : String} {t : Ty} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    {K : Machine P → Prop} (h : R.ReachedOver now K m) (point : R.nodeOf g.point = some (fi, k))
    (hb : R.prog[fi]? = some b) (hn : b.nodes[j]? = some node)
    (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fn args ws names false)) (mem : name ∈ names)
    (hd : b.decl? name = some (t, .own)) (ha : R.stateAt fi k = some a) {rs : Store} :
    Creation.Receiver (R.rootTy (g :: fs) rs) b a g.act name t ∧ Joins.Good (· ≠ SRoot.state name) a ∧
    ∃ o, R.outAt fi j = some o ∧ Joins.Carries k (o.atHeader k (reboundAt b k)).holders a.holders ∧
      (R.tc.primitive t = false → ∀ z ∈ o.holders, z.invalid = none → ∀ l ∈ z.targets,
        Joins.Resolved l → l.known.root = .binding name → l = .path (wholeOf name)) := by
  have real := h.1
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have hk := edge_lt real.2.1 hb hn hed
  have input := Realized.ins_of_stateAt hb ha
  obtain ⟨extra, pass⟩ := Joins.final_pass_for (allow := (· ≠ SRoot.state name)) real.1 real.2.1 hb
    (fun _ e => by cases e) (Creation.formation_roots_own real.2.2.2.1 hb hd)
  have settled : Joins.Good (· ≠ SRoot.state name) a := by
    have before := input
    rw [(pass.atNode hk).before] at before
    exact Option.some.inj (Option.some.inj before) ▸ (pass.goodAt hk).1
  have output := (pass.atNode hj).after
  let o := (Joins.output R.tc (R.pr fi) b extra (analyzeBody R.tc (R.pr fi) b).pass j).1
  have ho : ((analyzeBody R.tc (R.pr fi) b).pass.outs[j]?).bind id = some o := by
    rw [output]
    rfl
  have tr := Joins.edge_transfer pass real.2.1 hb hn hed ho input
  obtain ⟨u, _, hu⟩ : ∃ u, name ∈ o.live ∧ ∀ z ∈ o.holders, z.invalid = none →
      z ∈ (writeEffect (ctxAt R.tc (R.pr fi) b j) u (wholeOf name)).holders := by
    simp only [o, Joins.output, hn, Option.getD_some]
    exact resultOutput he mem
  refine ⟨⟨hd, ?_, Creation.declared_name real.2.2.2.2.2.2.2.2.1 hb hd, ?_⟩,
    settled, o, SeqRun.outAt_of (R := R) hb output, tr.refs, ?_⟩
  · simp [SeqRun.rootTy, stackRootTy, point, hb, hd]
  · exact h.result_live hb hn hed he mem ha
  · intro np z hz valid l hl resolved root
    have hz := hu z hz valid
    apply Creation.survives (c := ctxAt R.tc (R.pr fi) b j) resolved root
    exact Creation.valid_after_write (c := ctxAt R.tc (R.pr fi) b j) (st := u) hd np hz valid hl

end

end Kernel
