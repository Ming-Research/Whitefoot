import Whitefoot.OwnProofs.Exits
import Whitefoot.OwnProofs.OtherStrands
import Whitefoot.OwnProofs.ShareStep

/-!
# The row steps that keep the invariant (#1514)

The statements of `OwnProofs/Interface.lean` about one kind of row step each: a
step to the next node, a self transfer, a creation, a step that leaves scopes
and a call (`callEntryAgrees_of_obligations`, `CallSteps.lean`).
`otherStrandsAgree` gives the frames of every strand but the stepping one, and
`RowControl.allAgree_of_others` joins them with the stepping strand's. Its
waiting frames keep their agreement over the row (`suspendedFramesAgree`), and
`next_agrees` carries its running frame along the edge the step takes.

A creation writes the running frame's store twice after the row. The first
write is at the new object's state, which no frame reads
(`WaitingCreate.running_state`). The second is at an own-mode binding of the
frame, the one write `Creation.Installed.agrees` judges.
-/

namespace Kernel

theorem scopeExitStepAgrees : ScopeExitStepAgrees :=
  scopeExitStepAgrees_of_obligations rowEventsAgreeShared suspendedFramesAgree otherExitStacksAgree

/-- A row step that calls a function keeps the frame invariant (#1796). -/
theorem callEntryAgrees : CallEntryAgrees := by
  intro C P Ty _ _ R
  exact callEntryAgrees_of_obligations rowEventsAgreeShared otherStrandsAgree rowBoundarySelected R

namespace RowStepsAgree

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A step that goes on at a node of the same function keeps the invariant
where its running frame agrees at that node and its waiting frames agree. -/
private theorem next_agrees {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {n : P} {fn j k : Nat} {b : Body Ty}
    (hfrom : R.StepFrom m s st m') (run : RunningFrame R.code R.env m s st f)
    (hfr : st.frames = f :: callers) {M : Machine P} {e : List Effect}
    (left : m' = commit (M.setStrand
      { st with steps := st.steps + 1, frames := { f with point := n } :: callers }) e)
    (strands : M.strands = m.strands)
    (hj : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) (hk : R.nodeOf n = some (fn, k))
    (top : ∀ a, R.stateAt fn k = some a →
      CapturesCarried R.tc (reboundAt b k) a (R.val m f) (R.val m' { f with point := n }) m'.store f.act →
      frameAgrees R.tc (R.val m' { f with point := n }) m'.store m'.trace (R.rootTy st.frames m'.store)
        b f.act [] [] a = true)
    (rest : (R.valuedAt m).SuspendedAgree m' st.frames [] f callers) : R.AllAgree m' := by
  have real := hfrom.1.1
  have reach := hfrom.1.2.2.1
  have step := hfrom.2.2.2.1
  have hst := hfrom.2.2.1
  have hp := run.2.2.2.1
  have hm := run.2.2.2.2.1
  have here := RowControl.acting_found hfrom left strands rfl
  refine RowControl.allAgree_of_others otherStrandsAgree hfrom here (fun ended => ?_)
    (fun _ t x old new => RowControl.none_started hfrom left strands rfl t x old new)
  let g := { f with point := n }
  let z := { st with steps := st.steps + 1, frames := g :: callers }
  have run' : RunningFrame R.code R.env m' s z g :=
    ⟨reach.tail (s := .strand s) step, ended, here, hp, hm, callers, rfl⟩
  obtain ⟨fn', k', b', a, _, point, body, input, _⟩ := stateAt_running real run'
  have eqp : (fn, k) = (fn', k') := Option.some.inj (hk.symm.trans point)
  obtain ⟨ef, ek⟩ := Prod.mk.inj eqp
  subst fn'
  subst k'
  obtain rfl := Option.some.inj (hb.symm.trans body)
  have carried : CapturesCarried R.tc (reboundAt b k) a (R.val m f) (R.val m' g) m'.store f.act :=
    ((capturesKept_step real m m' s s s st z f g reach step hst (by rw [hfr]; exact List.mem_cons_self)
      here rfl).1 callers rfl fn k b a hk hb (Realized.ins_of_stateAt hb input)).1
  have types : R.rootTy (g :: callers) = R.rootTy st.frames := by
    rw [hfr]
    exact stackRootTy_point hj hk
  change R.StackAgrees m' z.awaited (pendingPlaces st.pending) (g :: callers)
  rw [Strand.awaited_run (show z.mode = .run from hm), hp]
  change R.FrameAgreesAt m' (g :: callers) g [] [] ∧ R.SuspendedAgree m' (g :: callers) [] g callers
  constructor
  · refine ⟨fn, k, b, a, hk, hb, input, ?_⟩
    rw [types]
    exact top a input carried
  · apply (suspendedAgree_after (R := R) (f' := g) real reach step hst hfr here rfl
      (g :: callers) []).mp
    have above := (suspendedAgree_point (R := R.valuedAt m) (m := m') (frames := st.frames)
      hj hk [] callers).mpr rest
    exact Creation.stack_types (R := R.valuedAt m) (fs := st.frames) types [] g callers above

/-- While a transfer binds the parameters, its old state has no live
own-mode binding beyond primitives. This follows from scope closure
because the abstract transfer event leaves that state unchanged. -/
private theorem transfer_live {R : Realized C P Ty} {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty}
    (hc : accepted R.tc R.pr R.prog = true) (hf : programFormed R.tc R.pr R.prog = true)
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs = [.transfer fn b.params.length]) :
    ∀ x ∈ a.live, ∀ t, b.decl? x = some (t, .own) → R.tc.primitive t = true := by
  obtain ⟨hj, _⟩ := List.getElem?_eq_some_iff.mp hn
  obtain ⟨hfn, _⟩ := List.getElem?_eq_some_iff.mp hb
  obtain ⟨extra, pass⟩ := Joins.final_pass hc hf hb
  have recd := pass.atNode hj
  have hi := Realized.ins_of_stateAt hb ha
  rw [recd.before] at hi
  have ho := recd.after
  simp only [Joins.output, hn, Option.getD_some, he, passEvents, List.foldl_cons, List.foldl_nil,
    evStep, Option.some.inj (Option.some.inj hi)] at ho
  simp only [programFormed, Bool.and_eq_true] at hf
  have h := List.all_eq_true.mp hf.1.1.2 fn (List.mem_range.mpr hfn)
  simp only [hb, List.all_eq_true, List.mem_range] at h
  have tx := h j hj
  simp only [hn, ho, Option.bind_some, id, Node.transfers, he, List.any_cons, Ev.isTransfer,
    Bool.true_or, Bool.not_true, Bool.false_or, Bool.and_eq_true] at tx
  intro x hx t hdecl
  simpa [hdecl] using List.all_eq_true.mp tx.2 x hx

/-- The frames of the stepping strand before a step of its running frame. -/
private theorem frames_before {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} (hfrom : R.StepFrom m s st m') (hp : st.pending = [])
    (hm : st.mode = .run) (hfr : st.frames = f :: callers) :
    RunningFrame R.code R.env m s st f ∧
      R.FrameAgreesAt m st.frames f [] [] ∧ R.SuspendedAgree m st.frames [] f callers := by
  obtain ⟨_, _, hss⟩ := stepBy_next hfrom.2.2.2.1
  have live := (stepStrand_next_shape hss).1
  refine ⟨⟨hfrom.1.2.2.1, live, hfrom.2.2.1, hp, hm, callers, hfr⟩, ?_⟩
  have stack := hfrom.2.1.2 live s st hfrom.2.2.1
  rw [Strand.awaited_run hm, hp] at stack
  rw [hfr] at stack ⊢
  exact stack

end RowStepsAgree

open RowStepsAgree in
/-- Block D (#1514): the step to the next node of the same function, including
a self transfer to its entry [FN-10], keeps the invariant in every program. -/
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
  obtain ⟨run, frame, callersAgree⟩ := frames_before hfrom hp hm hfr
  have hw := suspendedFramesAgree C P Ty R m s st f callers store evs (.goto n) hfrom.1 run hfr frame
    callersAgree hfrom.2.2.2.2.2 hres
  obtain ⟨fn, j, b, a, hj, hb, ha, before⟩ := frame
  obtain ⟨g, i, hg, hz⟩ := realizes_at real run
  rw [hj] at hg
  obtain ⟨eg, ei⟩ := Prod.mk.inj (Option.some.inj hg)
  subst g i
  have res := hres
  unfold Realized.result at res
  rw [res] at hz
  obtain ⟨c, input, node, hat, acts, leaves⟩ := stepRealizes_ok hz
  have formed := nodeFormed_of_programFormed real.2.1 hat
  obtain ⟨b', hb', hi, hn, rfl⟩ := nodeAt?_some hat
  rw [hb] at hb'
  cases hb'
  rw [Realized.ins_of_stateAt hb ha] at hi
  cases hi
  have single := SelfTransfer.singleton real.2.2.2.1 hb hn formed
  have checked := acts
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨k, hk, kind⟩ := SelfTransfer.target (tc := R.tc) (pr := R.pr fn) hn acts.2 single
  have lt := (List.getElem?_eq_some_iff.mp hn).1
  refine next_agrees hfrom run hfr left (Machine.afterRow_strands m s store evs) hj hb hk ?_ ?_
  · intro a' ha' carried
    rw [hs] at carried ⊢
    rw [ht]
    rcases kind with ⟨ordinary, edge⟩ | ⟨transfers, rfl⟩
    · obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 hb
      have ho := Realized.outAt_of (R := R) hb (pass.atNode lt).after
      exact edgeKeepsAgreement C P Ty R fn j k b node _ a' _ _ _ _ _ _ [] [] real.1 real.2.1 hb hn edge ho ha'
        carried (rowEventsAgreeShared C P Ty R m s st f fn j b node a _ store evs (.goto n) hfrom.1 run hj hb hn
          ordinary ha ho before (Realized.shares_of_running hfrom.2.2.2.2.1 run hj hb ha) hfrom.2.2.2.2.2 hres)
    · have event := single transfers
      have live := transfer_live (R := R) real.1 real.2.1 hb hn ha event
      have fit := (stepLeaves_parts leaves).fitsAfter
      rw [event] at fit
      have wf := real.2.1
      simp only [programFormed, Bool.and_eq_true] at wf
      have roots : RootsExist store := by
        rw [← hs]
        exact (PlaceFrame.reached (hfrom.1.2.2.1.tail (s := .strand s) hfrom.2.2.2.1)).2.1
      have types : R.rootTy st.frames store = R.rootTy st.frames m.store :=
        WaitingKept.types_kept hfrom.1 run hres hj hb hn (fun _ h => h) (by
          intro _ _ _ y p q mem
          rw [event] at mem
          simp at mem)
      have enter := Joins.entry_transfer (Nat.lt_of_le_of_lt (Nat.zero_le j) lt)
        (Realized.ins_of_stateAt hb ha')
      apply enter.agrees (Joins.entry_good (allow := fun _ => True) b (fun _ => trivial)) carried
      rw [types]
      refine SelfTransfer.Handoff.agrees (P := P) (Ty := Ty) {
        toTransferRow := SelfTransfer.TransferRow.ofStep R s j real hfrom.2.1.1 hb transfers event hres
          checked leaves
        rt := R.rootTy st.frames m.store, roots, cells := ?_, rows := ?_, oldLive := live, before, fit }
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, cells⟩ := real
        exact cells
      · intro e' hmemb
        have hrow := List.all_eq_true.mp wf.2.1 b (List.mem_of_getElem? hb)
        obtain ⟨⟨x, ty, mode⟩, mem, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hrow e' hmemb)
        simp only [Bool.and_eq_true, beq_iff_eq] at eq
        exact ⟨ty, by rw [← eq.1, ← eq.2]; exact mem⟩
  · exact (Realized.suspendedAgree_valuedAt (R := R.valuedAt m) (m := m)
      (x := m.afterRow s store evs) (y := m') (frames := st.frames)
      (hs.trans (Machine.afterRow_store m s store evs).symm) ht [] f callers (fun _ _ => rfl)).mp hw

namespace RowStepsAgree

open Creation

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- After the first write of a creation, some object is named by no root of
the store, and the trace still records what each binding selects. -/
private theorem created_tracked {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    {store : Store} {es : List RowEvent} {ctl : Control P} (reach : R.Reached m)
    (run : RunningFrame R.code R.env m s st f) (res : R.result m st f = .ok store es ctl) (o : ObjId) (x : Owned)
    (a : StrandId) :
    ∃ o', Tracked o' (store.setRoot (.state o) (some (.owned x)))
      (WaitingCreate.stateWritten (m.afterRow s store es) s a o x).trace := by
  apply tracked_unused
  intro r y ts hy targets
  by_cases eq : r = .state o
  · subst eq
    rw [Store.root?_setRoot_self] at hy
    cases hy
    cases targets
  · rw [Store.root?_setRoot_other _ _ eq] at hy
    obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAfter reach run res _ _ _ hy targets
    refine ⟨i, ?_⟩
    change lastBind (appendEvents (m.afterRow s store es).trace s a
      [.create o, Creation.written ⟨.state o, []⟩]) r = _
    simpa [append_cons, append_nil, last_push, Creation.written] using bound

/-- The running frame agrees with the state after its node once both writes
of a creation are made. -/
private theorem created_frame (d : RowContext C P Ty) {callers : List (Frame P)} {m' : Machine P}
    (frames : d.st.frames = d.f :: callers) {w : Owned → List ObjId} {x : Owned} {dest : Place} {n : P} {o : ObjId}
    (res : d.R.result d.m d.st d.f = .ok d.store d.events (.create .shared w x dest n))
    (written : WaitingCreate.Step d.R d.m m' d.strand d.st d.f callers d.store d.events x dest o n)
    (fresh : o ∉ d.st.holding) {name : String} {src : Src Ty} {stateTy : Ty}
    (last : d.node.evs.getLast? = some (.share name src stateTy)) (target : dest = Place.binding d.f.act name)
    (after : frameAgrees d.R.tc (d.R.val d.m d.f) d.store (d.m.afterRow d.strand d.store d.events).trace
      (d.R.rootTy d.st.frames d.store) d.b d.f.act [dest] [] d.output = true) :
    frameAgrees d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act [] []
      d.output = true := by
  have real := d.reached.1
  have form := formed_at real.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have own : d.b.isOwn name = true :=
    Guards.own_of_formed form _ (Ev.mem_of_getLast? last) name List.mem_cons_self
  obtain ⟨ty, decl, handle⟩ := created_handle real.2.2.2.1 d.body d.atNode last own
  obtain ⟨receives, whole⟩ := RowControl.handle_receiver d frames decl handle
    (share_output last (d.output_after.trans (Joins.passEvents_fst _ _ _).symm)) m'.store
  have middle := WaitingCreate.running_state d.reached d.running frames res fresh d.point d.body d.atNode d.ordinary
    last d.state d.out ((d.m.afterRow d.strand d.store d.events).originOf d.strand) after
  have types := WaitingCreate.handle_types d.reached d.running frames target d.point d.body own written.stored
  obtain ⟨o', track⟩ := created_tracked d.reached d.running res o x
    ((d.m.afterRow d.strand d.store d.events).originOf d.strand)
  have outside : passedRefsOutside (d.store.setRoot (.state o) (some (.owned x))) d.f.act = true := by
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

private theorem create_row (d : RowContext C P Ty) {callers : List (Frame P)} {m' : Machine P}
    (hfrom : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (below : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {w : Owned → List ObjId} {x : Owned} {dest : Place}
    {n : P} (ctl : d.ctl = .create .shared w x dest n) : d.R.AllAgree m' := by
  have real := d.reached.1
  have hp := d.running.2.2.2.1
  have hm := d.running.2.2.2.2.1
  have res := d.result
  have after := RowControl.after_row d rowEventsAgreeShared
  have acts := d.toRowRun.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have control := acts.2
  rw [ctl] at res after control
  obtain ⟨⟨name, src, stateTy, last, target⟩, k, next, edge⟩ := next_of_create (c := d.context) d.atNode control
  obtain ⟨mc, e, made, left⟩ := create_machine hfrom hp hm frames res
  have rest := createKeepsSuspended C P Ty d.R d.m m' d.strand d.st d.f callers d.store d.events w x dest n hfrom hp
    hm frames res (suspendedFramesAgree C P Ty d.R d.m d.strand d.st d.f callers d.store d.events _ d.reached
      d.running frames ⟨d.fn, d.j, d.b, d.input, d.point, d.body, d.state, d.agrees⟩ below d.history res)
  have top := created_frame d frames res (WaitingCreate.step_of hfrom d.running frames res)
    (Hold.unheld d.reached d.running.2.2.1 d.f.origin) last target after
  refine next_agrees hfrom d.running frames left
    ((create_strands made).trans (Machine.afterRow_strands d.m d.strand d.store d.events)) d.point d.body next ?_ rest
  intro a' ha' carried
  exact edgeKeepsAgreement C P Ty d.R d.fn d.j k d.b d.node _ a' _ _ _ _ _ _ [] [] real.1 real.2.1 d.body d.atNode
    edge d.out ha' carried top

end RowStepsAgree

/-- Block D (#1514): the creation of a shared object keeps the invariant in
every program. -/
theorem createStepAgrees : CreateStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store es w x d n hfrom hp hm hfr hres
  exact RowControl.ofRow hfrom hp hm hfr hres (fun _ same => by cases same)
    fun row step frames below ctl => RowStepsAgree.create_row row step frames below ctl

end Kernel
