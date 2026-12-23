import Whitefoot.OwnProofs.CallWaits
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.StatementBindingsTyped

/-!
# Part L4, block F, part 3 (#930): a return to a waiting caller

The step's new stack agrees when each of its frames does. After a callee's
row and the end of its activation, the caller and the older frames agree but
at the place the result goes to (`Realized.StepFrom.afterDrop`). A result
written to a whole binding of the caller, or discarded, completes the
return here.
-/

namespace Kernel

open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)

variable {C P Ty : Type}

/-! ## Installing the new stack and changing the valuation -/

/-- Strand `s` runs with the frames `frames` and owes no release. -/
private def Installed (m : Machine P) (s : StrandId) (frames : List (Frame P)) : Prop :=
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

private theorem emit_trace_store (m : Machine P) (store : Store) (s : StrandId) (ks : List EvKind) :
    (({ m with store } : Machine P).emit s ks).trace = (m.emit s ks).trace := by
  simp only [Machine.emit]
  split <;> rfl

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f g : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent}

omit [Code C P] in
private theorem Installed.agree {frames : List (Frame P)} (hi : Installed m' s frames)
    (others : m'.ended = none → ∀ t y, t ≠ s → m'.strand? t = some y →
      R.StackAgrees m' (pendingPlaces y.pending) y.frames)
    (ha : R.StackAgrees m' [] frames) : R.AllAgree m' := by
  obtain ⟨hr, x, found, hp, _, hx⟩ := hi
  refine ⟨hr, fun live t y hy => ?_⟩
  by_cases same : t = s
  · subst t
    obtain rfl := Option.some.inj (hy.symm.trans found)
    rw [hp, hx]
    exact ha
  · exact others live t y same hy

/-- A sequential program's step leaves no other strand. -/
private theorem Realized.StepFrom.alone (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    {frames : List (Frame P)} (hi : Installed m' s frames) {t : StrandId} {y : Strand P}
    (found : m'.strand? t = some y) : t = s := by
  obtain ⟨x, hx, _, _⟩ := reached_shape hseq h.1.1 (h.1.2.2.1.tail (s := .strand s) h.2.2.2.1)
  obtain ⟨_, z, foundZ, _⟩ := hi
  have one := RunShape.strand_eq hx found
  have two := RunShape.strand_eq hx foundZ
  rw [← ExitOthers.strand_id found, ← ExitOthers.strand_id foundZ, one, two]

omit [Code C P] in
/-- The places a waiting frame keeps ready read only bindings of that
frame and of the frames below it. -/
private theorem BelowView.pendingHeld {x y : Machine P} {n : Nat} (view : BelowView n x.store y.store)
    {g above : Frame P} {rest : List (Frame P)} {holes : List Place}
    (hs : ∀ w ∈ g :: rest, w.act.2 < n)
    (old : R.PendingHeld x g rest holes above) : R.PendingHeld y g rest holes above := by
  obtain ⟨⟨fn, j, b, a, hn, hb, hu, apart⟩, typed⟩ := old
  refine ⟨⟨fn, j, b, a, hn, hb, hu, fun w hw hvalid q hq => ?_⟩, fun d hd => ?_⟩
  · rw [view.root _ (show RootBelow n (.binding g.act w.name) from hs g List.mem_cons_self)] at hq
    exact apart w hw hvalid q hq
  · obtain ⟨fa, ja, b', t, h1, h2, h3, h4⟩ := typed d hd
    exact ⟨fa, ja, b', t, h1, h2, h3, (view.pendingPosition_frames (R := R) (List.cons_ne_nil _ _) hs d t).trans h4⟩

omit [Code C P] in
/-- A changed point on the frame above a waiting stack preserves its
call link when it stays in the same function. The link reads only its entry writes.
A local result can leave the list of pending sites at the same time. -/
private theorem BelowView.suspended {x y : Machine P} {n : Nat}
    {before after : List (Frame P)} (view : BelowView n x.store y.store)
    (hr : EarlierRefs n x.store) (hk : KeysBelow n x.store)
    (ht : ∀ r, RootBelow n r → R.rootTy after y.store r = R.rootTy before x.store r)
    (hv : KeepsHeldValid n x.store x.trace y.trace)
    (hw : rangesWellFormed y.store = true)
    {above next : Frame P} {holes : List Place}
    {extra : List Place} (outside : BelowView.Outside n extra)
    (writes : ∀ b : Body Ty, writeEntryPlaces y.store b above.act = writeEntryPlaces x.store b above.act)
    (hs : ∀ z ∈ fs, z.act.2 < n)
    (hact : next.act = above.act) (hd : next.dests = above.dests)
    (hfn : (R.nodeOf next.point).map Prod.fst = (R.nodeOf above.point).map Prod.fst)
    (old : (R.valuedAt m).SuspendedAgree x before (extra ++ holes) above fs) :
    (R.valuedAt m).SuspendedAgree y after holes next fs := by
  induction fs generalizing above next holes with
  | nil => trivial
  | cons z zs ih =>
    rw [Realized.SuspendedAgree] at old ⊢
    rw [hd]
    rw [List.append_assoc] at old
    obtain ⟨⟨fn, j, b, a, hn, hb, hu, hf⟩, ⟨fg, k, fa, ja, hg, hab, hwait⟩,
      ⟨⟨fn', j', b', a', hn', hb', hu', apart⟩, typed⟩, tail⟩ := old
    have hz := hs z List.mem_cons_self
    refine ⟨⟨fn, j, b, a, hn, hb, hu, ?_⟩, ?_, ⟨⟨fn', j', b', a', hn', hb', hu', ?_⟩, ?_⟩, ?_⟩
    · exact view.frame hz hr ht hk outside hv hw hf
    · change R.nodeOf above.point = some (fa, ja) at hab
      rw [hab, Option.map_some] at hfn
      obtain ⟨⟨fa', ja'⟩, hn', eq⟩ := Option.map_eq_some_iff.mp hfn
      change fa' = fa at eq
      subst fa'
      refine ⟨fg, k, fa, ja', hg, hn', ?_⟩
      rw [hact, hd]
      exact view.waits hz writes hwait
    · intro w hw hvalid q hq
      rw [view.root _ (show RootBelow n (.binding z.act w.name) from hz)] at hq
      have c := apart w hw hvalid q hq
      simp only [List.all_append, Bool.and_eq_true] at c ⊢
      exact c.2
    · intro d hdm
      rw [hd] at hdm
      obtain ⟨fa2, ja2, b2, t2, h1, h2, h3, h4⟩ := typed d hdm
      change R.nodeOf above.point = some (fa2, ja2) at h1
      rw [h1, Option.map_some] at hfn
      obtain ⟨⟨fa', ja'⟩, hn2, eq⟩ := Option.map_eq_some_iff.mp hfn
      change fa' = fa2 at eq
      subst fa'
      refine ⟨fa2, ja', b2, t2, hn2, h2, h3, ?_⟩
      exact (view.pendingPosition_frames (R := R) (frames := z :: zs) (List.cons_ne_nil _ _) hs d t2).trans h4
    · exact ih (view.writes hz) (fun w hw => hs w (List.mem_cons_of_mem _ hw)) rfl rfl rfl tail

/-- A call's new head has a node even if its first row gets stuck.
Realization at the reached machine supplies it before judging that row. -/
private theorem Realized.StepFrom.entryNode {fn : Nat} {b : Body Ty}
    (h : R.StepFrom m s st m') (hi : Installed m' s (f :: fs)) (hend : m'.ended = none)
    (hn : R.nodeOf f.point = some (fn, 0)) (hb : R.prog[fn]? = some b) :
    0 < b.nodes.length := by
  obtain ⟨_, x, hs, hp, hm, hf⟩ := hi
  have hr := h.1.2.2.1.tail (s := .strand s) h.2.2.2.1
  have run : RunningFrame R.code R.env m' s x f := ⟨hr, hend, hs, hp, hm, fs, hf⟩
  obtain ⟨i, j, he, hstep⟩ := realizes_at h.1.1 run
  have eq := Option.some.inj (he.symm.trans hn)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  unfold stepRealizes stepRealizesAt at hstep
  split at hstep
  · cases hstep
  · rename_i c a node hat
    obtain ⟨b', hb', _, hnode, _⟩ := nodeAt?_some hat
    have eq := Option.some.inj (hb'.symm.trans hb)
    subst b'
    exact (List.getElem?_eq_some_iff.mp hnode).1

/-- An activation that waits before and after the step keeps its entire
valuation. -/
private theorem Realized.StepFrom.waitingVal (h : R.StepFrom m s st m') {x0 : Frame P}
    {rest : List (Frame P)} (hs0 : st.frames = x0 :: rest)
    (hi : Installed m' s (f :: fs)) {x y : Frame P} (hx : x ∈ rest)
    (hy : y ∈ fs) (ha : y.act = x.act) : R.val m' y = R.val m x := by
  obtain ⟨_, t, hs, _, _, hf⟩ := hi
  exact (capturesKept_of_realizes h.1.1 m m' s s s st t x y h.1.2.2.1 h.2.2.2.1
    h.2.2.1 (by rw [hs0]; exact List.mem_cons_of_mem _ hx) hs ha).2.2 x0 rest f fs hs0 hx hf hy

/-- A call leaves its caller waiting at the resume node, whose valuation
carries the captured symbols the caller's valid references at that node
name, from the calling frame's valuation before the step. -/
private theorem Realized.StepFrom.resumeCarried (h : R.StepFrom m s st m')
    (hs : st.frames = f :: fs) {callee g : Frame P} (hi : Installed m' s (callee :: g :: fs))
    (ha : g.act = f.act) {fn k : Nat} {b : Body Ty} {u : AState Ty}
    (hk : R.nodeOf g.point = some (fn, k)) (hb : R.prog[fn]? = some b)
    (hu : R.stateAt fn k = some u) :
    CapturesCarried R.tc (reboundAt b k) u (R.val m f) (R.val m' g) m'.store g.act := by
  obtain ⟨_, t, hst, _, _, hf⟩ := hi
  exact ((capturesKept_of_realizes h.1.1 m m' s s s st t f g h.1.2.2.1 h.2.2.2.1
    h.2.2.1 (by rw [hs]; exact List.mem_cons_self) hst ha).2.1 fs callee (g :: fs) hs hf
    List.mem_cons_self fn k b u hk hb (Realized.ins_of_stateAt hb hu)).1

/-- At return only symbols still captured at the resume node are
needed for the new head. Every older frame continues to wait. -/
theorem Realized.StepFrom.resumeVal (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true)
    (hs : st.frames = f :: g :: fs) (hi : Installed m' s (g :: fs))
    (ha : (R.valuedAt m).FrameAgreesAt m' (g :: fs) g [] [])
    (hw : (R.valuedAt m).SuspendedAgree m' (g :: fs) [] g fs) : R.AllAgree m' := by
  refine hi.agree (fun _ _ _ ne found => (ne (h.alone hseq hi found)).elim) ?_
  constructor
  · obtain ⟨_, t, hst, _, _, hf⟩ := hi
    obtain ⟨fn, j, b, a, hn, hb, hu, hg⟩ := ha
    refine ⟨fn, j, b, a, hn, hb, hu, ?_⟩
    have hm : g ∈ st.frames := by rw [hs]; exact List.mem_cons_of_mem _ List.mem_cons_self
    rw [frameAgrees_of_capturesKept (R := R) h.1.1 h.1.2.2.1 h.2.2.2.1 h.2.2.1 hm hst hf
      rfl hn hb hu]
    exact hg
  · have hv : ∀ x ∈ fs, R.val m' x = R.val m x := by
      intro x hx
      exact h.waitingVal hs hi (List.mem_cons_of_mem _ hx) hx rfl
    exact (Realized.suspendedAgree_valuedAt (R := R) (x := m') (y := m') rfl rfl [] g fs hv).mp hw

private theorem Realized.StepFrom.callPlaced {entry resume : P} {args : List (String × Held)}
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
theorem Realized.StepFrom.callControl {entry resume : P} {args : List (String × Held)}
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
theorem Realized.StepFrom.callOthers {entry resume : P} {args : List (String × Held)}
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
private theorem UpdatePush.checkedArgs (u : UpdatePush R) :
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
theorem UpdatePush.oldValue (u : UpdatePush R) :
    ∃ t name old, u.ctx.body.placeTy u.ctx.tc u.target = some t ∧
      argumentLayoutTyped u.ctx.tc u.ctx.body u.target = true ∧ u.body.result = some t ∧
      (u.body.params[0]?).map (·.2.1) = some t ∧ u.args[0]? = some (name, Held.owned old) ∧
      fitsTy u.ctx.tc t old = true ∧
      updateMatches u.ctx (R.val u.before u.caller) u.store u.caller.act u.input
        (stateBeforeLast u.ctx u.input u.node.evs) u.node.evs u.events u.target [u.dest] old = true := by
  have matched := u.checkedArgs.2
  simp only [callArgsMatch, u.last, paramTys, u.declared, Option.map_some, Option.getD_some,
    List.length_map, Bool.and_eq_true] at matched
  obtain ⟨t, name, old, param, arg, fit, same⟩ :=
    (checked_update (c := u.ctx) (val := R.val u.before u.caller) (store := u.store)
      (act := u.caller.act) (sa := stateBeforeLast u.ctx u.input u.node.evs) (written := u.actuals)
      (updateMatches u.ctx (R.val u.before u.caller) u.store u.caller.act u.input
        (stateBeforeLast u.ctx u.input u.node.evs) u.node.evs u.events u.target [u.dest])
      (u.body.params.map (fun x : String × Ty × BindMode => x.2.1)) (u.args.take u.body.params.length) matched.1.1).2.2
  have positive := (List.getElem?_eq_some_iff.mp param).1
  rw [List.length_map] at positive
  rw [List.getElem?_take_of_lt positive] at arg
  rw [List.getElem?_map] at param
  have types : u.ctx.body.placeTy u.ctx.tc u.target = some t ∧
      argumentLayoutTyped u.ctx.tc u.ctx.body u.target = true ∧ u.body.result = some t := by
    obtain ⟨b, hb, _, hn, ctx⟩ := nodeAt?_some u.lookup
    have h := typed_last_event u.step.1.1.2.2.2.1 hb hn u.last
    rw [ctx]
    change b.placeTy R.tc u.target = some t ∧ argumentLayoutTyped R.tc b u.target = true ∧ _
    cases hp : b.placeTy R.tc u.target with
    | none => simp [evTyped, u.declared, hp] at h
    | some v =>
      simp only [evTyped, u.declared, hp, param, Bool.and_eq_true] at h
      obtain rfl := Option.some.inj (beq_iff_eq.mp h.1.2)
      exact ⟨rfl, h.1.1.1, beq_iff_eq.mp h.1.1.2⟩
  exact ⟨t, name, old, types.1, types.2.1, types.2.2, param, arg, fit, same⟩

/-- The target and each reference argument are compared at the same
boundary, with the same interpretation of covers. Taking a value compares
the whole argument. Copying compares only the storage its write selects. -/
private theorem UpdatePush.matchWrites (u : UpdatePush R)
    (selected : resolvePlace u.ctx.tc u.ctx.body (R.val u.before u.caller) u.store u.caller.act u.target =
      some (.one u.dest)) :
    u.writeSelections := by
  obtain ⟨names, matched⟩ := u.checkedArgs
  obtain ⟨b, hb, hin, hn, ctx⟩ := nodeAt?_some u.lookup
  let c := ctxAt R.tc (R.pr u.fn) b u.j
  change u.ctx = c at ctx
  have ha := Realized.stateAt_of (R := R) hb hin
  rw [ctx] at matched
  obtain ⟨cb, hcb, sub, bind, _, call⟩ := u.step.checkedEntry u.pending u.mode u.frames u.result
    hb hn ha u.last (fa := u.fa) (ws := u.written) rfl names matched
  have eq := Option.some.inj (hcb.symm.trans u.declared)
  subst cb
  have params := (u.step.1.comparedRows hb hn ha u.last u.declared sub).1
  have attr := u.step.1.attributedWrites hb hn ha u.last sub
  obtain ⟨_, store, _, x, sx, fx⟩ := u.step.callControl u.pending u.mode u.frames u.result
  obtain ⟨y, sy, fy⟩ := u.pushed
  have eq := Option.some.inj (sy.symm.trans sx)
  subst y
  have act := congrArg Frame.act (List.cons.inj (fy.symm.trans fx)).1
  dsimp only [UpdatePush.writeSelections]
  rw [ctx] at selected ⊢
  obtain ⟨node, hn', _, ctrl, _⟩ :=
    u.step.realizedNode u.pending u.mode u.frames u.result u.point hb ha
  have eq := Option.some.inj (hn'.symm.trans hn)
  subst node
  obtain ⟨k, _, _, _, _, edge, _⟩ := callEdge (R := R) (m := u.before) (f := u.caller) hn ctrl
  obtain ⟨_, out, _⟩ := u.step.1.edgeStates hb hn ha u.last edge
  let row := u.step.callContext u.pending u.mode u.frames u.result u.point hb hn ha out
    u.last (fa := u.fa) (ws := u.written) rfl
  obtain ⟨G, now, prior, _, cut, good, shared, facts, _⟩ := row.sharedBeforeLast u.last
  have ready := updateReady (accepted_last_event u.step.1.1.1 u.lookup u.last)
  rw [ctx] at ready
  obtain ⟨_, _, old, _, _, _, _, _, _, valid⟩ := u.oldValue
  rw [ctx] at valid
  obtain ⟨l, hl, target, includes, left⟩ := CallAccess.selectedTarget (d := row) (old := old)
    (split_last u.last) cut good shared ready rfl selected valid
  have formed := call.rowBefore (d := row) (e := .update u.target u.fa u.actuals u.written)
    u.last (fa := u.fa) (ws := u.written) rfl u.declared cut
  intro w hw
  rw [store, act] at hw
  obtain ⟨d, i, p, v, _, hd, cat, sel, hwritten, _⟩ :=
    call.writeActual bind params attr hw
  have a := sel.toRowActual
  have entry := a.substituted hd
  rw [cat] at entry
  refine ⟨i, d.path.subst p, l, entry, hl, ?_⟩
  split
  · obtain ⟨q, hq, rfl⟩ := heldRowPlaces_target hwritten
    obtain ⟨r, hr, x, hx, right⟩ := a.baseOperand call good shared (formed _ _ _ _ a)
    have targets : v.targets = some x.places := by
      cases v <;> simp [Held.sel?] at hx <;> subst x <;> rfl
    rw [targets, Option.getD_some] at hq
    refine ⟨p, r, q, a.actual, hr, ov_covers_below q _, ?_⟩
    intro sep
    exact ((RowComparison.compare facts left right).2.2 sep).1 u.dest includes q hq
  · obtain ⟨r, hr, x, hw', right⟩ := a.operand call good shared (formed _ _ _ _ a) hwritten
    refine ⟨r.extend (d.path.steps.map RowStep.toStepR), ?_, ?_⟩
    · rw [RowComparison.resolve_row_subst]
      exact List.mem_map_of_mem hr
    · intro sep
      exact ((RowComparison.compare facts left right).2.2 sep).1 u.dest includes w hw'

/-- Both sides of the call-site comparison are interpreted at the
boundary before the update. Sharing at later boundaries alone would
lose a holder invalidated by this very event. -/
theorem updateEntryApart : UpdateEntryApart :=
  fun _ _ _ _ _ _ u => updateEntryApart_of_push u u.matchWrites

omit [Code C P] [DecidableEq Ty] in
/-- The same lookup equality applies when pushing a frame and when
dropping it. Roots of the top activation are the only exception. -/
theorem topRootTy (hseq : R.prog.sequential = true) (g : Frame P) (fs : List (Frame P))
    (st : Store) (r : Root) (ho : ∀ x, r ≠ .binding g.act x) :
    R.rootTy (g :: fs) st r = R.rootTy fs st r := by
  cases r with
  | binding a x =>
    have hne : g.act ≠ a := by
      intro he
      exact ho x (by rw [he])
    simp [Realized.rootTy, stackRootTy, hne]
  | state o => rw [RowKept.state_untyped hseq, RowKept.state_untyped hseq]
  | _ => rfl

/-- After a call each root outside the new activation has the type it had
after the row. The new activation holds no reference in a statement binding,
so it types no state, and the older frames' bindings are as they were. -/
theorem Realized.StepFrom.callTypes {entry resume : P} {args : List (String × Held)}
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
    (BelowView.bind store act args).rootTy_eq (R := R) older r
  rw [← same, ← low]
  cases r with
  | binding a x =>
    have hne : act ≠ a := by
      intro he
      exact out x (by rw [he])
    simp [Realized.rootTy, stackRootTy, callee, hne]
  | state o =>
    have fresh := StatementBindings.fresh_entry (R := R) (t := bindArgs store act args) (c := callee) h.1 rfl
      (h.callFresh hp hm hs hr).2.1 ⟨fa, hen, by rw [hcb]; exact names⟩ rfl rfl
    have none : (cb.atomicBinders.find? fun x =>
        (bindArgs store act args).root? (.binding act x) == some (.ref ⟨.state o, []⟩)) = none := by
      apply List.find?_eq_none.mpr
      intro x hx held
      exact fresh fa 0 cb hen hcb x hx _ (beq_iff_eq.mp held)
    simp only [Realized.rootTy, stackRootTy, List.findSome?_cons, callee, hen, hcb, Option.bind_some, none,
      Option.bind_none]
  | _ => rfl

/-- Install the actuals and their entry copies in the fresh frame. The
resume edge supplies the range invariant on the store left by the row.
The callee's first node may also be a loop header. -/
theorem Realized.StepFrom.calleeFrame {entry resume : P} {args : List (String × Held)}
    {dests : List Place} (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hend : m'.ended = none)
    {fn j k fa : Nat} {b cb : Body Ty} {u : AState Ty}
    (hfn : R.nodeOf f.point = some (fn, j))
    (hk : R.nodeOf resume = some (fn, k)) (hen : R.nodeOf entry = some (fa, 0))
    (hcb : R.prog[fa]? = some cb) (names : args.map Prod.fst = cb.boundNames)
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
      (R.rootTy st.frames store) b f.act dests [] u = true)
    (hv : ArgumentValues R.tc store (R.rootTy st.frames store) cb args) :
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
private theorem Realized.StepFrom.callVal (h : R.StepFrom m s st m')
    (hs : st.frames = f :: fs) {fn k : Nat} {b : Body Ty} {a : AState Ty}
    (hk : R.nodeOf g.point = some (fn, k)) (hb : R.prog[fn]? = some b)
    (hu : R.stateAt fn k = some a) (callee : Frame P)
    (hi : Installed m' s (callee :: g :: fs))
    (others : m'.ended = none → ∀ t y, t ≠ s → m'.strand? t = some y →
      R.StackAgrees m' (pendingPlaces y.pending) y.frames)
    (head : R.FrameAgreesAt m' (callee :: g :: fs) callee [] [])
    (caller : frameAgrees R.tc (R.val m' g) m'.store m'.trace (R.rootTy (callee :: g :: fs) m'.store)
      b g.act callee.dests [] a = true)
    (waits : R.WaitsHeldAt m' g callee) (pending : R.PendingHeld m' g fs callee.dests callee)
    (older : (R.valuedAt m).SuspendedAgree m' (callee :: g :: fs) callee.dests g fs) :
    R.AllAgree m' := by
  have hrest : ∀ x ∈ fs, R.val m' x = R.val m x := by
    intro x hx
    exact h.waitingVal hs hi hx (List.mem_cons_of_mem _ hx) rfl
  apply hi.agree others
  refine ⟨head, ⟨fn, k, b, a, hk, hb, hu, caller⟩, waits, pending, ?_⟩
  exact (Realized.suspendedAgree_valuedAt (R := R) (m := m) (x := m') (y := m')
    (frames := callee :: g :: fs) rfl rfl callee.dests g fs hrest).mp older

/-- Once the callee and its link to the caller are established, the
argument fold preserves agreement all the way down the old stack.
Only the caller's point changes. Its result and every older pending
result remain exempt at exactly the same places as after the row. -/
theorem Realized.StepFrom.callBelow {entry resume : P} {args : List (String × Held)}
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
    (hag : frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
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
  have view : BelowView act.2 row.store m'.store := by
    rw [hrow, hst]
    exact BelowView.bind store act args
  have href : EarlierRefs act.2 row.store := by rw [hrow]; exact hpost _
  have keys : KeysBelow act.2 row.store := by
    rw [hrow]
    exact keysAfterRow h.1 (h.running hp hm hs) hr _
  have ht : ∀ r, RootBelow act.2 r → R.rootTy frames m'.store r = R.rootTy st.frames row.store r := by
    rw [hrow, hst]
    exact fun r hroot => h.callTypes hp hm hs hr hfn hk hen hcb names r (RootBelow.outside hroot)
  have hv : KeepsHeldValid act.2 row.store row.trace m'.trace := by
    rw [htr]
    exact fun r _ _ _ _ _ hv => bindEvents_valid row st.id act args r
      (afterRow_record h.2.1.1 _ _ _) (.inl hv)
  have ranges : rangesWellFormed m'.store = true := by
    obtain ⟨_, _, _, _, _, _, _, hf⟩ := head
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hf
    exact hf.1.2.2.2
  have hfa : f.act.2 < act.2 := hlt f (by rw [hs]; exact List.mem_cons_self)
  have hfs : ∀ z ∈ fs, z.act.2 < act.2 := by
    intro z hz
    exact hlt z (by rw [hs]; exact List.mem_cons_of_mem _ hz)
  have carried := h.resumeCarried (g := caller) hs hi rfl hk hb hu
  have others : m'.ended = none → ∀ t y, t ≠ s → m'.strand? t = some y →
      R.StackAgrees m' (pendingPlaces y.pending) y.frames := by
    intro live t y ne found
    rw [h.callOthers hp hm hs hr ne] at found
    exact (hothers C P Ty R m m' s t st y h live ne found).2
  apply h.callVal (g := caller) hs hk hb hu callee hi others head
  · apply hedge C P Ty R fn j k b node o u (R.val m f) (R.val m' caller) m'.store m'.trace
      (R.rootTy frames m'.store) f.act dests [] h.1.1.1 h.1.1.2.1 hb hn hed ho hu carried
    apply view.frame hfa href ht keys (BelowView.noChange _) hv ranges
    rw [hrow]
    exact hag
  · refine ⟨fn, k, fa, 0, hk, hen, ?_⟩
    rw [hst]
    exact waits
  · exact pending
  · refine view.suspended (R := R) href keys ht hv ranges (above := f) (BelowView.noChange _)
      (view.writes hfa) hfs rfl rfl ?_
      (h.waitingAfterRow hw hp hm hs hr)
    change (R.nodeOf resume).map Prod.fst = (R.nodeOf f.point).map Prod.fst
    rw [hk, hfn]
    rfl

/-- Pop the callee before writing a result. The caller and its callers
still allow exactly the same pending destinations as before the pop. -/
theorem Realized.StepFrom.afterDrop {r : List Owned} {y : Machine P}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hw : SuspendedFramesAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: g :: fs)
    (hr : R.result m st f = .ok store evs (.ret r))
    (hstore : y.store = store.dropActivation f.act)
    (htrace : y.trace = ((m.afterRow st.id store evs).emit st.id
      (activationEnd (m.afterRow st.id store evs) f.act)).trace) :
    (∃ o, Creation.Tracked o y.store y.trace) ∧
    (R.valuedAt m).FrameAgreesAt y (g :: fs) g f.dests [] ∧
    (R.valuedAt m).PendingHeld y g fs f.dests f ∧
    (R.valuedAt m).SuspendedAgree y (g :: fs) f.dests g fs := by
  let row := m.afterRow st.id store evs
  have hrow : row.store = store := (afterRow_state m st.id store evs).1
  have safe : Creation.Safe row := by
    have origins := Creation.origins_at (R := R) hseq h.1.1
    have before := Creation.safe_reached hseq h.1.1 origins h.1.2.2.1
    have writes := (before.strands st (List.mem_of_find?_eq_some h.2.2.1)).1
    exact (before.row (origins m before) (h.running hp hm hs) writes hr).1
  constructor
  · have track := trackedStore (safe.drop st.id f.act)
    have hes : (row.emit st.id (activationEnd row f.act)).store = store := by
      simp only [Machine.emit, safe.record, ↓reduceIte, hrow]
    rw [hstore, htrace]
    change ∃ o, Creation.Tracked o (store.dropActivation f.act)
      (row.emit st.id (activationEnd row f.act)).trace
    rw [Machine.dropActivation_store, hes] at track
    exact track
  have closed : EarlierRefs f.act.2 row.store := by
    rw [hrow]
    exact (h.rowBound hp hm hs hr).1 _
  have keys : KeysBelow f.act.2 row.store := by
    rw [hrow]
    exact keysAfterRow h.1 (h.running hp hm hs) hr _
  have valid : KeepsHeldValid f.act.2 row.store row.trace y.trace := by
    rw [htrace]
    exact closed.endValid (act := f.act) keys safe st.id
  have view : BelowView f.act.2 row.store y.store := by
    rw [hrow, hstore]
    exact BelowView.drop store f.act
  have ty : ∀ q, RootBelow f.act.2 q → R.rootTy (g :: fs) y.store q = R.rootTy st.frames row.store q := by
    rw [Realized.rootTy_store hseq (g :: fs) y.store row.store, hs]
    exact fun q hq => (topRootTy (R := R) hseq f _ row.store q (RootBelow.outside hq)).symm
  have stack := h.1.stack h.live h.2.2.1
  rw [hs, StackBelow] at stack
  have older := StackBelow.lt stack.2.2.2
  have middle := older g List.mem_cons_self
  have old := h.waitingAfterRow hw hp hm hs hr
  rw [Realized.SuspendedAgree] at old
  obtain ⟨⟨fn, j, b, a, hn, hb, hu, hf⟩, _, pending, tail⟩ := old
  have ranges : rangesWellFormed y.store = true := by
    have before : rangesWellFormed row.store = true := by
      simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at hf
      exact hf.1.2.2.2
    rw [hstore, ← hrow]
    exact RootKept.dropActivation_ranges f.act before
  refine ⟨⟨fn, j, b, a, hn, hb, hu, view.frame middle closed ty keys (BelowView.noChange _) valid ranges hf⟩,
    view.pendingHeld (R := R.valuedAt m) older pending, ?_⟩
  exact view.suspended (R := R) (above := g) (next := g) closed keys ty valid ranges
    (BelowView.noChange _) (view.writes middle)
    (fun z hz => older z (List.mem_cons_of_mem _ hz)) rfl rfl rfl tail

/-- A lifecycle write of an owned result changes the store by a single
put. It emits the write access and no reference binding. -/
private theorem resultWrite {n u : Machine P} {d : Place} {v : Owned} {holding : List ObjId}
    (hr : n.record = true) (hw : lifecycleWrite n s holding d (.owned v) = .ok u) :
    u.record = true ∧ n.store.put d (some (.owned v)) = some u.store ∧
    u.trace = (n.emit s [.access { kind := .write, place := d }]).trace := by
  have he : EvKind.ofWrite { kind := .write, place := d } d (.owned v) =
      [.access { kind := .write, place := d }] := by
    cases hd : d.path <;> simp [EvKind.ofWrite, RowEvent.ofWrite, hd, Held.targets, RowEvent.toEvKind]
  simp only [lifecycleWrite, he] at hw
  split at hw
  · cases hw
    refine ⟨?_, ?_, ?_⟩
    · simp [Machine.emit, hr]
    · simp only [Machine.emit, hr, ↓reduceIte]
      assumption
    · exact emit_trace_store _ _ _ _
  · cases hw

/-- Dropping an activation keeps the record and the strands an emitted
event reads, so it leaves the trace an emission makes. -/
private theorem emit_trace_drop (m : Machine P) (act : ActId) (s : StrandId) (ks : List EvKind) :
    ((m.dropActivation act).emit s ks).trace = (m.emit s ks).trace := by
  unfold Machine.emit
  by_cases hr : m.record = true
  · have hd : (m.dropActivation act).record = true := hr
    simp only [hd, hr, ↓reduceIte] <;> rfl
  · have hd : ¬(m.dropActivation act).record = true := hr
    simp only [hd, hr] <;> rfl

/-- Writing one result is one lifecycle write. -/
private theorem writePairs_one (n : Machine P) (s : StrandId) (holding : List ObjId) (d : Place)
    (v : Held) : writePairs n s holding [(d, v)] = lifecycleWrite n s holding d v := by
  cases hw : lifecycleWrite n s holding d v <;> simp [writePairs, hw]

/-- A return to an older frame first drops the returning activation.
Only a recorded destination causes a write, to precisely that place. -/
theorem Realized.StepFrom.returnControl {r : List Owned} (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: g :: fs)
    (hr : R.result m st f = .ok store evs (.ret r)) :
    let row := m.afterRow st.id store evs
    let ended := row.emit st.id (activationEnd row f.act)
    let dropped := store.dropActivation f.act
    Installed m' s (g :: fs) ∧
      ((f.dests = [] ∧ m'.store = dropped ∧ m'.trace = ended.trace) ∨
       ∃ d v, f.dests = [d] ∧ r = [v] ∧ dropped.put d (some (.owned v)) = some m'.store ∧
         m'.trace = (ended.emit st.id [.access { kind := .write, place := d }]).trace ∧
         ∃ fn j t, R.nodeOf f.point = some (fn, j) ∧ fitsTy R.tc t v = true ∧
           R.ResultSite m.store g fn d t) := by
  let row := m.afterRow st.id store evs
  let ended := row.emit st.id (activationEnd row f.act)
  let dropped := store.dropActivation f.act
  let before := ended.dropActivation f.act
  have hrec : row.record = true := afterRow_record h.2.1.1 st.id store evs
  have hstore : row.store = store := (afterRow_state m st.id store evs).1
  have hend : ended.store = store := by simp [ended, Machine.emit, hrec, hstore]
  have hdrop : before.store = dropped := by
    change ended.store.dropActivation f.act = dropped
    rw [hend]
  have hpre : before.record = true := by
    simp [before, ended, Machine.dropActivation, Machine.dropActivations, Machine.emit, hrec]
  have hstr : before.strands = m.strands := by
    change (row.emit st.id (activationEnd row f.act)).strands = m.strands
    rw [Machine.emit_strands]
    exact (afterRow_state m st.id store evs).2.2
  have hreach := (h.returnSite hs).1
  have shape := savedDests h hs
  obtain ⟨n, eff, hc, rfl⟩ := h.control hp hm hs hr
  obtain ⟨x, hw, rfl, rfl, _⟩ := applyControl_ret_cons hc
  rcases shape with hd | ⟨d, hd⟩
  · rw [hd] at hw
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, writePairs] at hw
    cases hw
    exact ⟨installed_step _ _ (found_of_strands hstr h.2.2.1) h.strandId hp hm hpre, .inl ⟨hd, hdrop, rfl⟩⟩
  · obtain ⟨fn, j, cb, a, hn, hb, _⟩ := (h.beforeRow hp hm hs).1
    obtain ⟨t, v, _, rfl, hfit, hsite⟩ := h.received hp hm hs hr hn hb hd
    rw [hd] at hw
    simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, List.map_cons, List.map_nil,
      List.zip_cons_cons, List.zip_nil_left, writePairs_one,
      show ({ st with steps := st.steps + 1 } : Strand P).reached d = d from hreach d] at hw
    obtain ⟨hu, hput, ht⟩ := resultWrite hpre hw
    rw [hdrop] at hput
    refine ⟨installed_step _ _ (found_of_strands ((lifecycleWrite_strands hw).trans hstr) h.2.2.1) h.strandId
        hp hm hu,
      .inr ⟨d, v, hd, rfl, hput, ?_, fn, j, t, hn, hfit, hsite⟩⟩
    exact ht.trans (emit_trace_drop ended f.act st.id _)

omit [Code C P] [DecidableEq Ty] in
/-- The result and the argument temporaries have different names.
Consequently a local commit preserves both sources of entry writes. -/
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
  have arg (i : Nat) := same _ (Creation.argument_machine i)
  unfold writeEntryPlaces
  apply congrArg (fun k : RowEntry → List Place => b.row.flatMap k)
  funext e
  cases b.params.findIdx? (·.1 == e.path.param) with
  | none => simp [entry]
  | some i => simp [entry, arg]

/-- A return writes an owned value. Even for a nested target, the
binding that changes therefore holds an owned value afterwards. -/
theorem resultRoot {u v : Store} {d : Place} {w : Owned}
    (put : u.put d (some (.owned w)) = some v) :
    ∃ z, v = u.setRoot d.root (some (.owned z)) := by
  simp only [Store.put] at put
  split at put
  · exact ⟨w, (Option.some.inj put).symm⟩
  · split at put
    all_goals first
      | (cases put; done)
      | (obtain ⟨z, _, eq⟩ := Option.map_eq_some_iff.mp put; exact ⟨z, eq.symm⟩)

omit [Code C P] [DecidableEq Ty] in
private theorem EarlierRefs.writeValid {n : Nat} {u : Store} {tr : History} {d : Place}
    (hr : EarlierRefs n u) (hk : KeysBelow n u) (hd : ¬RootBelow n d.root)
    (view : BelowView n u m'.store)
    (recorded : ∀ r w ts, m'.store.root? r = some w → w.targets = some ts →
      ∃ i, lastBind m'.trace r = some (i, ts, w.support))
    (s a : StrandId) (ht : m'.trace = tr.push ⟨s, Creation.written d, a, false⟩) :
    KeepsHeldValid n u tr m'.trace := by
  intro r below w ts hw targets valid
  obtain ⟨i, last⟩ := recorded r w ts ((view.root r below).trans hw) targets
  rw [ht] at last ⊢
  simp only [Creation.last_push, Creation.written] at last
  have bound := (selection_targets targets).mp (hr _ (ov_root?_mem hw) below)
  have other (q : Place) (hq : RootBelow n q.root) : q.root ≠ d.root := by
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

omit [Code C P] in
/-- An owned value written to a declared binding of the frame `above` leaves
every older frame in agreement, and discharges the place `d` it is written to
where the step left that pending (`extra`). None of them can refer into
`above`, even through a range base or a key set, so an exemption at `d` covers
nothing they read. A return to a local binding, the handle a creation writes
and a joined strand's result all end this way. -/
theorem localWriteBelow {x y : Machine P} {frames : List (Frame P)} {above : Frame P}
    {name : String} {v : Owned} {d : Place} {a : StrandId} {extra : List Place} (under : ∀ q ∈ extra, q = d)
    (root : d.root = .binding above.act name) (user : machineName name = false)
    (stored : y.store = x.store.setRoot (.binding above.act name) (some (.owned v)))
    (trace : y.trace = x.trace.push ⟨s, Creation.written d, a, false⟩)
    (earlier : EarlierRefs above.act.2 x.store) (keys : KeysBelow above.act.2 x.store)
    (recorded : ∀ r w ts, y.store.root? r = some w → w.targets = some ts →
      ∃ i, lastBind y.trace r = some (i, ts, w.support))
    (ranges : rangesWellFormed x.store = true)
    (types : R.rootTy frames y.store = R.rootTy frames x.store)
    (older : ∀ z ∈ fs, z.act.2 < above.act.2)
    (old : (R.valuedAt m).SuspendedAgree x frames extra above fs) :
    (R.valuedAt m).SuspendedAgree y frames [] above fs := by
  have view : BelowView above.act.2 x.store y.store := by
    rw [stored]
    exact BelowView.commit _ _ _ _
  have away : ¬RootBelow above.act.2 d.root := by
    rw [root]
    exact Nat.lt_irrefl _
  have valid : KeepsHeldValid above.act.2 x.store x.trace y.trace :=
    earlier.writeValid keys away view recorded s a trace
  have outside : BelowView.Outside above.act.2 extra := by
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

/-- A return to a binding of the caller, or to a part of that binding,
discharges the pending destination throughout the older stack. Earlier
activations cannot refer into the caller, even through a range base. -/
private theorem Realized.StepFrom.localReturnBelow {r : List Owned} {d : Place} {name : String}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hw : SuspendedFramesAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: g :: fs)
    (hr : R.result m st f = .ok store evs (.ret r)) (hd : f.dests = [d])
    (root : d.root = .binding g.act name) (user : machineName name = false) :
    (R.valuedAt m).SuspendedAgree m' (g :: fs) [] g fs := by
  obtain ⟨_, control⟩ := h.returnControl hp hm hs hr
  rcases control with ⟨discard, _⟩ | ⟨q, v, hq, _, put, trace, _⟩
  · rw [hd] at discard
    cases discard
  have eq := (List.cons.inj (hq.symm.trans hd)).1
  subst q
  let ended := (m.afterRow st.id store evs).emit st.id
    (activationEnd (m.afterRow st.id store evs) f.act)
  let x := { ended with store := store.dropActivation f.act }
  obtain ⟨_, head, _, tail⟩ := h.afterDrop hseq (y := x) hw hp hm hs hr rfl rfl
  rw [hd] at tail
  obtain ⟨z, commit⟩ := resultRoot put
  rw [root] at commit
  have ranges : rangesWellFormed x.store = true := by
    obtain ⟨_, _, _, _, _, _, _, hf⟩ := head
    simp only [frameAgrees, Bool.and_eq_true] at hf
    exact (Bool.and_eq_true_iff.mp hf.1.2.2).2
  have earlier : EarlierRefs g.act.2 x.store := by
    have cut := (h.rowBound hp hm hs hr).1 g.act.2
    exact fun p mem => cut p (List.mem_filter.mp mem).1
  have keys : KeysBelow g.act.2 x.store := by
    intro r w below found
    have dropped := Store.root?_of_dropActivation found
    exact keysAfterRow h.1 (h.running hp hm hs) hr _ r w below dropped
  have safe := Creation.safe_reached hseq h.1.1 (Creation.origins_at (R := R) hseq h.1.1)
    (h.1.2.2.1.tail (s := .strand s) h.2.2.2.1)
  have recOn : ended.record = true := by
    simp [ended, Machine.emit, afterRow_record h.2.1.1]
  have stack := h.1.stack h.live h.2.2.1
  simp only [hs, StackBelow] at stack
  exact localWriteBelow (R := R) (x := x) (fun _ h => List.mem_singleton.mp h) root user commit
    (resultTrace (ended := ended) (m' := m') (s := st.id) (d := d) recOn trace) earlier keys
    (fun _ _ _ hw ht => recordedHolder safe hw ht) ranges
    (Realized.rootTy_store (R := R) hseq (g :: fs) m'.store x.store)
    (StackBelow.lt stack.2.2.2.2.2.2) tail

/-! ## Receiving a result at a whole binding -/

omit [Code C P] in
private theorem resultOutput {c : Ctx Ty} {input : AState Ty} {events : List (Ev Ty)}
    {fn : Nat} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {name : String}
    (he : events.getLast? = some (.call fn args ws (some name) false)) :
    ∃ u, (passEvents c input events).1 = (writeEffect c u (wholeOf name)).bind name := by
  have binds (a : AState Ty) :
      ∃ u, (callStep c a args ws (some name)).1 = (writeEffect c u (wholeOf name)).bind name := by
    unfold callStep
    generalize args.foldl _ (a, ([] : List OwnRejection)) = z
    cases z
    exact ⟨_, rfl⟩
  rw [split_last he]
  unfold passEvents
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact binds _

/-- Read the destination at the actual successor, including a backedge.
The call binds the name last, and the settled pass preserves its liveness. -/
theorem Realized.Reached.receiver {fi j k fn : Nat} {node : Node Ty} {b : Body Ty}
    {a : AState Ty} {name : String} {t : Ty} {args : List (Arg Ty)} {ws : List (RPlace Ty)}
    (h : R.Reached m) (point : R.nodeOf g.point = some (fi, k))
    (hb : R.prog[fi]? = some b) (hn : b.nodes[j]? = some node)
    (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fn args ws (some name) false))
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
  obtain ⟨u, hu⟩ : ∃ u, o = (writeEffect (ctxAt R.tc (R.pr fi) b j) u (wholeOf name)).bind name := by
    simp only [o, Joins.output, hn, Option.getD_some]
    exact resultOutput he
  refine ⟨⟨hd, ?_, Creation.declared_name real.2.2.2.2.2.2.2.2.1 hb hd, ?_⟩,
    settled, o, Realized.outAt_of (R := R) hb output, tr.refs, ?_⟩
  · simp [Realized.rootTy, stackRootTy, point, hb, hd]
  · apply (tr.live name).mp
    show name ∈ o.live
    rw [hu]
    simp only [AState.bind]
    split
    · rename_i yes
      simpa using yes
    · simp
  · intro np z hz valid l hl resolved root
    rw [hu] at hz
    apply Creation.survives (c := ctxAt R.tc (R.pr fi) b j) resolved root
    exact Creation.valid_after_write (c := ctxAt R.tc (R.pr fi) b j) (st := u) hd np hz valid hl

/-- A single-place holder can keep naming the binding. A range with
that base would lose its selection, including when the range is empty. -/
private def SelectsInside (r : Root) : Held → Prop
  | .owned _ => False
  | .ref q _ => q.root = r ∧ q.path ≠ []
  | .range q _ _ => q.root = r

/-- What would leave a reference selecting the old contents of a binding
is what a waiting frame keeps clear of its pending destinations. -/
theorem SelectsInside.selectsInside {act : ActId} {name : String} {x : Held}
    (sel : SelectsInside (.binding act name) x) : x.selectsInside (Place.binding act name) = true := by
  cases x with
  | owned => exact sel.elim
  | ref q =>
    obtain ⟨r, path⟩ := q
    obtain ⟨hr, hp⟩ := sel
    change r = _ at hr
    subst hr
    simpa [Held.selectsInside, Place.covers, Place.binding] using hp
  | range q es =>
    obtain ⟨r, path⟩ := q
    change r = _ at sel
    subst sel
    simp [Held.selectsInside, Place.covers, Place.binding]

omit [Code C P] in
/-- A write of a whole binding leaves selecting the binding, of the references
the analysis holds valid, only those to the whole of it, where none of them
selects inside it. -/
theorem wholeTargets_of_clear {allow : SRoot → Prop} {a : AState Ty} {act : ActId} {name : String}
    {tc : TypeCells Ty} {val : Valuation} {u : Store}
    (hg : Joins.Good allow a) (off : ∀ r, allow r → r ≠ .state name)
    (clear : ∀ z ∈ a.holders, z.invalid = none → ∀ x, u.root? (.binding act z.name) = some x →
      x.selectsInside (Place.binding act name) = false) :
    Creation.WholeTargets tc val u act a name := by
  intro z hz hv l hl
  obtain ⟨nd, root⟩ := hg.holders.paths z hz l hl
  refine ⟨nd, by rw [Joins.known_root]; exact off _ root, ?_⟩
  intro same x ts hx ht hit
  have encl := Joins.encloses_of_selects (Bool.and_eq_true_iff.mp hit).1
  have start := Joins.enclose_prefix (tc := tc) (v := val) (st := u) l.known.steps
    (rootSel u act l.known.root) nd encl
  rw [same] at start
  have roots : Creation.RootsAt (· = Root.binding act name) (rootSel u act (.binding name)) :=
    Creation.RootsAt.one (p := Place.binding act name) rfl
  have avoid : ¬ SelectsInside (.binding act name) x := fun sel => by
    have hit := sel.selectsInside
    rw [clear z hz hv x hx] at hit
    cases hit
  cases x with
  | owned => cases ht
  | range q es => exact (avoid (roots q (start.2 q rfl))).elim
  | ref q =>
    have eq : [q] = ts := Option.some.inj ht
    subst ts
    have hr := roots q (.inl (start.1 q List.mem_cons_self))
    have hp : q.path = [] := Classical.byContradiction fun ne => avoid ⟨hr, ne⟩
    obtain ⟨r, path⟩ := q
    change r = Root.binding act name at hr
    change path = [] at hp
    subst r path
    exact ⟨rfl, rfl⟩

/-- At a whole binding the possible interference is a valid reference to
the old contents. The caller keeps its destination clear of every
reference it holds valid at the resume node (`Realized.PendingHeld`), so
none selects inside the binding. -/
theorem Realized.StepFrom.bindingReturn {fi j k fn : Nat} {node : Node Ty} {b : Body Ty}
    {name : String} {t : Ty} {args : List (Arg Ty)} {ws : List (RPlace Ty)} {v : Owned}
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hw : SuspendedFramesAgree)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: g :: fs)
    (hr : R.result m st f = .ok store evs (.ret [v]))
    (hd : f.dests = [Place.binding g.act name])
    (point : R.nodeOf g.point = some (fi, k)) (hb : R.prog[fi]? = some b)
    (hn : b.nodes[j]? = some node) (hed : k ∈ node.succ ∨ node.back = some k)
    (he : node.evs.getLast? = some (.call fn args ws (some name) false))
    (decl : b.decl? name = some (t, .own)) (fit : fitsTy R.tc t v = true) :
    R.AllAgree m' := by
  obtain ⟨hi, control⟩ := h.returnControl hp hm hs hr
  rcases control with ⟨discard, _⟩ | ⟨q, w, hq, hv, put, trace, _⟩
  · rw [hd] at discard
    cases discard
  have eq := (List.cons.inj (hq.symm.trans hd)).1
  have eqv := (List.cons.inj hv).1
  subst q w
  let ended := (m.afterRow st.id store evs).emit st.id
    (activationEnd (m.afterRow st.id store evs) f.act)
  let y := { ended with store := store.dropActivation f.act }
  obtain ⟨⟨o, track⟩, head, pending, _⟩ := h.afterDrop hseq (y := y) hw hp hm hs hr rfl rfl
  rw [hd] at head pending
  obtain ⟨fi', k', b', a, hpoint, hbody, state, before⟩ := head
  change R.nodeOf g.point = some (fi', k') at hpoint
  obtain ⟨ef, ek⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans hpoint))
  subst fi' k'
  change R.prog[fi]? = some b' at hbody
  have eb := Option.some.inj (hb.symm.trans hbody)
  subst b'
  change R.stateAt fi k = some a at state
  change frameAgrees R.tc (R.val m g) y.store y.trace (R.rootTy (g :: fs) y.store) b g.act
    [Place.binding g.act name] [] a = true at before
  rw [Realized.rootTy_store hseq (g :: fs) y.store m'.store] at before
  obtain ⟨recv, good, _⟩ :=
    h.1.receiver (g := g) (fs := fs) (rs := m'.store) point hb hn hed he decl state
  have outside : passedRefsOutside y.store g.act = true := by
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at before
    exact before.1.2.2.1
  rw [Place.binding, Store.put_root] at put
  have install : Creation.Installed o g.act name y.store m'.store y.trace v :=
    ⟨(Option.some.inj put).symm, track, outside, recv.user⟩
  have clear : ∀ z ∈ a.holders, z.invalid = none → ∀ x, y.store.root? (.binding g.act z.name) = some x →
      x.selectsInside (Place.binding g.act name) = false := by
    intro z hz valid x hx
    obtain ⟨⟨fi', k', b', a', hpoint', _, state', apart⟩, _⟩ := pending
    change R.nodeOf g.point = some (fi', k') at hpoint'
    obtain ⟨ef', ek'⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans hpoint'))
    subst fi' k'
    change R.stateAt fi k = some a' at state'
    obtain rfl := Option.some.inj (state.symm.trans state')
    simpa using apart z hz valid x hx
  have recOn : ended.record = true := by
    simp [ended, Machine.emit, afterRow_record h.2.1.1]
  have written := resultTrace (m' := m') (s := st.id) (d := Place.binding g.act name) recOn trace
  refine h.resumeVal hseq hs hi ⟨fi, k, b, a, point, hb, state, ?_⟩
    (h.localReturnBelow hseq hw hp hm hs hr hd rfl recv.user)
  exact install.agrees recv fit
    (wholeTargets_of_clear good (fun _ away => away) clear)
    before st.id (ended.originOf st.id) written

/-- A call without a destination resumes immediately after the pop,
whether the returned value is absent or discarded. -/
theorem returnAgrees_discard {r : List Owned} (hw : SuspendedFramesAgree)
    (h : R.StepFrom m s st m') (hseq : R.prog.sequential = true) (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: g :: fs) (hr : R.result m st f = .ok store evs (.ret r))
    (hd : f.dests = []) : R.AllAgree m' := by
  obtain ⟨hi, hctl⟩ := h.returnControl hp hm hs hr
  rcases hctl with ⟨_, hstore, htrace⟩ | ⟨d, v, eq, _⟩
  · have after := h.afterDrop hseq (y := m') hw hp hm hs hr hstore htrace
    rw [hd] at after
    exact h.resumeVal hseq hs hi after.2.1 after.2.2.2
  · rw [hd] at eq
    cases eq

end

end Kernel
