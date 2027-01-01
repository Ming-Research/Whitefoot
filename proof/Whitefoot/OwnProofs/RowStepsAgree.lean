module

public import Whitefoot.OwnProofs.Exits
public import Whitefoot.OwnProofs.OtherStrandsAgree
public import Whitefoot.OwnProofs.ShareStep
public import Whitefoot.OwnProofs.CallSteps

/-!
# The row steps that keep the invariant (#1514)

The statements of `OwnProofs/StepObligations.lean` about one kind of row step each: a
step to the next node, a creation, a step that leaves scopes
and a call (`callEntryAgrees_of_obligations`, `CallSteps.lean`).
`otherStrandsAgree` gives the frames of every strand but the stepping one, and
`RowControl.allAgree_of_others` joins them with the stepping strand's. Its
waiting frames keep their agreement over the row (`suspendedFramesAgree`), and
`StackNext.moved` or `StackNext.along` carries its running frame to the node the
step goes to.

A creation writes the running frame's store twice after the row. The first
write is at the new object's state, which no frame reads
(`WaitingCreate.running_state`). The second is at an own-mode binding of the
frame, the one write `Creation.Installed.agrees` judges.
-/

@[expose] public section


namespace Kernel

theorem scopeExitStepAgrees : ScopeExitStepAgrees :=
  scopeExitStepAgrees_of_obligations rowEventsAgreeShared suspendedFramesAgree otherExitStacksAgree

/-- A row step that calls a function keeps the frame invariant (#1796). -/
theorem callEntryAgrees : CallEntryAgrees := by
  intro C P Ty _ _ R
  exact callEntryAgrees_of_obligations rowEventsAgreeShared otherStrandsAgree rowBoundarySelected R

namespace RowStepsAgree

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Every ordinary call and update installs both typed bindings for each
reference parameter. Obtain positions from the evaluation cuts and use
the actual successor strand, including when the new machine stops. -/
theorem call_positions {d : RowDone C P Ty} {out : Machine P} {entry resume : P}
    {args : List (String × Held)} {dests : List Place} {rest : List (Frame P)}
    (step : d.R.StepFrom d.m d.strand d.st out) (stack : d.st.frames = d.f :: rest)
    (ctl : d.ctl = .call entry args dests resume) :
    ∃ st g fa cb, out.strand? d.strand = some st ∧ st.frames = g :: { d.f with point := resume } :: rest ∧
      g.point = entry ∧ d.R.nodeOf entry = some (fa, 0) ∧ d.R.prog[fa]? = some cb ∧
      EntriesTyped.FramePositions d.R.tc out.store (d.R.rootTy st.frames out.store) cb g.act (entryState cb) := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨_, fa, e, ws, next, _, enter, last, callee, _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  obtain ⟨_, other, cb, _, _, target, body, _⟩ := rowCallArguments d ctl
  have same : other = fa := (Prod.mk.inj (Option.some.inj (target.symm.trans enter))).1
  subst other
  obtain ⟨⟨_, bind⟩, _⟩ := d.checkedCall ctl last callee body
  have values := d.callValues rowEventsAgreeShared rowBoundarySelected d.history.agree ctl enter body
  have positions := EntryKeys.call_positions (d := d) ctl last callee body
  have ran := d.ran
  rw [ctl] at ran
  have pending := d.running.2.2.2.1
  have mode := d.running.2.2.2.2.1
  obtain ⟨_, _, _, st, found, frames⟩ := step.callControl pending mode stack ran
  refine ⟨st, _, fa, cb, found, frames, rfl, enter, body, ?_⟩
  rw [frames]
  exact step.calleePositions pending mode stack ran d.point next enter body values positions
    ⟨(step.callFresh pending mode stack ran).2.2.1, bind.distinct, bind.names, bind.copies⟩

theorem call_bindings {d : RowDone C P Ty} {out : Machine P} {entry resume : P}
    {args : List (String × Held)} {dests : List Place} {rest : List (Frame P)}
    (step : d.R.StepFrom d.m d.strand d.st out) (stack : d.st.frames = d.f :: rest)
    (ctl : d.ctl = .call entry args dests resume) :
    ∃ st g fa cb, out.strand? d.strand = some st ∧ st.frames = g :: { d.f with point := resume } :: rest ∧
      g.point = entry ∧ d.R.nodeOf entry = some (fa, 0) ∧ d.R.prog[fa]? = some cb ∧
      EntriesTyped.FrameBindings d.R.tc out.store (d.R.rootTy st.frames out.store) cb g.act (entryState cb) := by
  obtain ⟨st, g, fa, cb, found, frames, point, target, body, pos⟩ := call_positions (d := d) step stack ctl
  exact ⟨st, g, fa, cb, found, frames, point, target, body, pos.bindings⟩

/-- A step that goes on at a node of the same function keeps the invariant
where the stack it leaves its strand agrees. -/
private theorem next_agrees {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {n : P}
    (hfrom : R.StepFrom m s st m') (pend : st.pending = []) (mode : st.mode = .run) {M : Machine P} {e : List Effect}
    (left : m' = commit (M.setStrand
      { st with steps := st.steps + 1, frames := { f with point := n } :: callers }) e)
    (strands : M.strands = m.strands)
    (stack : ∀ X : Strand P, m'.strand? s = some X → X.frames = { f with point := n } :: callers →
      R.StackAgrees m' [] [] X.frames) : R.AllAgree m' := by
  have here := RowControl.acting_found hfrom left strands rfl
  refine RowControl.allAgree_of_others otherStrandsAgree hfrom here (fun _ => ?_)
    (fun _ t x old new => RowControl.none_started hfrom left strands rfl t x old new)
  have now := stack _ here rfl
  show R.StackAgrees m' st.awaited (pendingPlaces st.pending) _
  rw [Strand.awaited_run mode, pend]
  exact now

end RowStepsAgree

open RowStepsAgree in
/-- Block D (#1514): the step to the next node of the same function keeps the
invariant in every program. -/
theorem gotoStepAgrees : GotoStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs n hfrom hp hm hfr hres
  obtain ⟨e, left⟩ := goto_machine hfrom hp hm hfr hres
  have hs : m'.store = store := by
    rw [left]
    exact Machine.afterRow_store m s store evs
  have ht : m'.trace = (m.afterRow s store evs).trace := by
    rw [left]
    rfl
  have real := hfrom.1.1
  obtain ⟨run, frame, callersAgree⟩ := StackNext.before hfrom hp hm hfr
  have hw := suspendedFramesAgree C P Ty R m s st f callers store evs (.goto n) hfrom.1 run hfr frame
    callersAgree hfrom.2.2.2.2.2.1 hres
  obtain ⟨fn, j, b, a, hj, hb, ha, before⟩ := frame
  have hz := realizes_at_node real run hj
  have res := hres
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, input, node, hat, acts, _⟩ := stepRealizes_ok hz
  obtain ⟨b', hb', hi, hn, rfl⟩ := nodeAt?_some hat
  rw [hb] at hb'
  cases hb'
  rw [Realized.ins_of_stateAt hb ha] at hi
  cases hi
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨k, hk, edge⟩ := NodeEntry.target (tc := R.tc) (pr := R.pr fn) hn acts.2
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 hb
  have reaches : k < b.nodes.length := ExitHistory.edge_lt (R := R) real.2.1 hb hn edge
  obtain ⟨a', ha'⟩ : ∃ a', R.stateAt fn k = some a' :=
    ⟨_, Realized.stateAt_of (R := R) hb (pass.atNode reaches).before⟩
  refine next_agrees hfrom hp hm left (Machine.afterRow_strands m s store evs) fun X found now =>
    StackNext.moved hfrom hfr (cs := f.children) found now hj hb hk ha' ?_ ?_
  · intro carried
    rw [hs] at carried ⊢
    rw [ht]
    have ho := SeqRun.outAt_of (R := R) hb (pass.atNode lt).after
    exact edgeKeepsAgreement C P Ty R fn j k b node _ a' _ _ _ _ _ _ [] [] real.1 real.2.1 hb hn edge ho ha'
      carried (rowEventsAgreeShared C P Ty R m s st f fn j b node a _ store evs (.goto n) hfrom.1 run hj hb hn
        ha ho before (SeqRun.shares_of_running hfrom.2.2.2.2.1 run hj hb ha) hfrom.2.2.2.2.2.1 hres)
  · exact (SeqRun.suspendedAgree_valuedAt (R := R.valuedAt m) (m := m)
      (x := m.afterRow s store evs) (y := m') (frames := st.frames)
      (hs.trans (Machine.afterRow_store m s store evs).symm) ht [] f callers (fun _ _ => rfl)).mp hw

namespace RowStepsAgree

open Creation

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- After the first write of a creation, some object is named by no root of
the store, and the trace still records what each binding selects. -/
private theorem created_tracked {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {es : List RowEvent} {ctl : Control P} (reach : R.Reached m)
    (run : R.Running m s st f) (res : R.result m st f = .ok store es ctl) (k : ObjKind) (o : ObjId) (x : Owned)
    (a : StrandId) :
    ∃ o', Tracked o' (store.setRoot (k.root o) (some (.owned x)))
      (WaitingCreate.stateWritten (m.afterRow s store es) s a k o x).trace := by
  apply tracked_unused
  intro r y ts hy targets
  by_cases eq : r = k.root o
  · subst eq
    rw [Store.root?_setRoot_self] at hy
    cases hy
    cases targets
  · rw [Store.root?_setRoot_other _ _ eq] at hy
    obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAfter reach run res _ _ _ hy targets
    refine ⟨i, ?_⟩
    change lastBind (appendEvents (m.afterRow s store es).trace s a
      [.create o, Creation.written ⟨k.root o, []⟩]) r = _
    simpa [append_cons, append_nil, last_push, Creation.written] using bound

/-- The running frame agrees with the state after its node once both writes
of a creation are made. -/
private theorem created_frame (d : RowDone C P Ty) {callers : List (Frame P)} {m' : Machine P}
    (frames : d.st.frames = d.f :: callers) {k : ObjKind} {w : Owned → List ObjId} {x : Owned} {dest : Place} {n : P} {o : ObjId}
    (res : d.R.result d.m d.st d.f = .ok d.store d.events (.create k w x dest n))
    (written : WaitingCreate.Step d.R d.m m' d.strand d.st d.f callers d.store d.events x dest k o n)
    (fresh : o ∉ d.st.holding) (unmade : d.m.obj? o = none) {name : String} {src : Src Ty} {stateTy : Ty}
    (last : d.node.evs.getLast? = some (.share name src stateTy)) (target : dest = Place.binding d.f.act name)
    (after : frameAgrees d.R.lent d.R.tc (d.R.val d.m d.f) d.store (d.m.afterRow d.strand d.store d.events).trace
      (d.R.rootTy d.st.frames d.store) d.b d.f.act [dest] [] d.output = true) :
    frameAgrees d.R.lent d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act [] []
      d.output = true := by
  have real := d.reached.1
  have form := formed_at real.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have own : d.b.isOwn name = true :=
    Guards.own_of_formed form _ (Ev.mem_of_getLast? last) name List.mem_cons_self
  obtain ⟨ty, decl, handle⟩ := created_handle real.2.2.2.1 d.body d.atNode last own
  obtain ⟨receives, whole⟩ := RowControl.handle_receiver d frames decl handle
    (share_output last (d.output_after.trans (Joins.passEvents_fst _ _ _).symm)) m'.store
  have middle := WaitingCreate.running_state d.reached d.history d.running frames res fresh unmade d.point d.body d.atNode
    last d.state d.out ((d.m.afterRow d.strand d.store d.events).originOf d.strand) after
  have types := WaitingCreate.landed_types d.reached (List.mem_of_find?_eq_some d.running.2.2.1) frames target
    d.point d.body own written.stored
  obtain ⟨o', track⟩ := created_tracked d.reached d.running res k o x
    ((d.m.afterRow d.strand d.store d.events).originOf d.strand)
  have outside : passedRefsOutside (d.store.setRoot (k.root o) (some (.owned x))) d.f.act = true := by
    have facts := middle
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at facts
    exact facts.1.2.2.1
  have stored := written.stored
  rw [target, Place.binding, Store.put_root] at stored
  have install := Installed.mk (value := .handle o) (Option.some.inj stored).symm track outside receives.user
  have trace := written.trace.trans (WaitingCreate.append_one _ _ _ _)
  rw [target] at trace
  rw [target, ← types] at middle
  exact install.agrees receives (by simp [fitsTy, fitsF, handle]) (whole _ _) middle _ _ trace

theorem create_row (d : RowDone C P Ty) {callers : List (Frame P)} {m' : Machine P}
    (hfrom : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {k : ObjKind} {w : Owned → List ObjId} {x : Owned} {dest : Place}
    {n : P} (ctl : d.ctl = .create k w x dest n) : d.R.AllAgree m' ∧ d.R.LeftWith m' d.f := by
  have hp := d.running.2.2.2.1
  have hm := d.running.2.2.2.2.1
  have res := d.ran
  have after := RowControl.after_row d rowEventsAgreeShared
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  rw [ctl] at res after control
  obtain ⟨⟨name, src, stateTy, last, target⟩, j', next, edge⟩ := next_of_create (c := d.context) d.atNode control
  obtain ⟨mc, e, made, left⟩ := create_machine hfrom hp hm frames res
  have rest := createKeepsSuspended C P Ty d.R d.m m' d.strand d.st d.f callers d.store d.events k w x dest n hfrom hp
    hm frames res (suspendedFramesAgree C P Ty d.R d.m d.strand d.st d.f callers d.store d.events _ d.reached
      d.running frames ⟨d.fn, d.j, d.b, d.input, d.point, d.body, d.state, d.agrees⟩ below d.history res)
  have top := created_frame d frames res (WaitingCreate.step_of hfrom d.running frames res)
    (Hold.unheld d.reached d.running.2.2.1 d.f.origin) (WaitingCreate.unmade_next d.reached d.f.origin) last target after
  refine ⟨?_, RowControl.left_with d top⟩
  exact next_agrees hfrom hp hm left
    ((create_strands made).trans (Machine.afterRow_strands d.m d.strand d.store d.events)) fun X found now =>
    StackNext.along hfrom frames (cs := d.f.children) found now d.point d.body d.atNode next edge d.out top rest

end RowStepsAgree

/-- Block D (#1514): the creation of an object keeps the invariant in
every program. -/
theorem createStepAgrees : CreateStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store es k w x d n hfrom hp hm hfr hres
  exact RowControl.ofRow (Q := fun R _ => R.AllAgree m') hfrom hp hm hfr hres
    fun row step frames below ctl => (RowStepsAgree.create_row row step frames below ctl).1

end Kernel
