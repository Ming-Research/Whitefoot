import Whitefoot.OwnProofs.Exits
import Whitefoot.OwnProofs.OtherStrands

/-!
# The row steps that keep the invariant (#1514)

The statements of `OwnProofs/Interface.lean` about one kind of row step each:
a step to the next node, a self transfer, a creation and a step that leaves
scopes. `otherStrandsAgree` gives the frames of every strand but the stepping
one. The stepping strand's waiting frames keep their agreement over the row
(`suspendedFramesAgree`), and `next_agrees` carries its running frame along the
edge the step takes.

A creation writes the running frame's store twice after the row. The first
write is at the new object's state, which no frame reads
(`WaitingCreate.running_state`). The second is at an own-mode binding of the
frame, the one write `Creation.Installed.agrees` judges.
-/

namespace Kernel

theorem scopeExitStepAgrees : ScopeExitStepAgrees :=
  scopeExitStepAgrees_of_obligations rowEventsAgreeShared suspendedFramesAgree otherExitStacksAgree

namespace RowStepsAgree

/-- A step that replaces its strand and leaves the machine's other strands. -/
private theorem strand_after {P : Type} {m m' M : Machine P} {s : StrandId} {st z : Strand P} {e : List Effect}
    (step : m' = commit (M.setStrand z) e) (found : m.strand? s = some st)
    (strands : M.strands = m.strands) (id : z.id = st.id) :
    m'.strand? s = some z ∧ ∀ t, t ≠ s → m'.strand? t = m.strand? t := by
  have own : z.id = s := id.trans (strand?_id found)
  have same : ∀ t, M.strand? t = m.strand? t := by
    intro t
    unfold Machine.strand?
    rw [strands]
  subst step
  constructor
  · rw [ScopeExit.strand?_commit_set, same, found]
    simp [own]
  · intro t other
    rw [ScopeExit.strand?_commit_set, same]
    simp [own, other]

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A step that goes on at a node of the same function keeps the invariant
where its running frame agrees at that node and its waiting frames agree. -/
private theorem next_agrees {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {callers : List (Frame P)} {n : P} {fn j k : Nat} {b : Body Ty}
    (hfrom : R.StepFrom m s st m') (run : RunningFrame R.code R.env m s st f)
    (hfr : st.frames = f :: callers) (record : m'.record = m.record)
    (here : m'.strand? s =
      some { st with steps := st.steps + 1, frames := { f with point := n } :: callers })
    (others : ∀ t, t ≠ s → m'.strand? t = m.strand? t)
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
  refine ⟨record.trans hfrom.2.1.1, ?_⟩
  intro ended t y hy
  by_cases other : t = s
  case neg =>
    exact (otherStrandsAgree C P Ty R m m' s t st y hfrom ended other ((others t other).symm.trans hy)).2
  have found : m'.strand? s = some y := by
    rw [← other]
    exact hy
  obtain rfl := Option.some.inj (here.symm.trans found)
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
    ((capturesKept_of_realizes real m m' s s s st z f g reach step hst (by rw [hfr]; exact List.mem_cons_self)
      here rfl).1 callers rfl fn k b a hk hb (Realized.ins_of_stateAt hb input)).1
  have types : R.rootTy (g :: callers) = R.rootTy st.frames := by
    rw [hfr]
    exact stackRootTy_point hj hk
  change R.StackAgrees m' (pendingPlaces st.pending) (g :: callers)
  rw [hp]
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
  rw [hp] at stack
  rw [hfr] at stack ⊢
  exact stack

end RowStepsAgree

open RowStepsAgree in
/-- Block D (#1514): the step to the next node of the same function, including
a self transfer to its entry [FN-10], keeps the invariant in every program. -/
theorem gotoStepAgrees : GotoStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs n hfrom hp hm hfr hres
  obtain ⟨e, left⟩ := goto_machine hfrom hp hm hfr hres
  obtain ⟨here, others⟩ := strand_after left hfrom.2.2.1 (Machine.afterRow_strands m s store evs) rfl
  have hs : m'.store = store := by
    rw [left]
    exact Machine.afterRow_store m s store evs
  have ht : m'.trace = (m.afterRow s store evs).trace := by
    rw [left]
    rfl
  have hr : m'.record = m.record := by
    rw [left]
    exact Machine.afterRow_record m s store evs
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
  refine next_agrees hfrom run hfr hr here others hj hb hk ?_ ?_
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

open RowStepsAgree Creation in
/-- Block D (#1514): the creation of a shared object keeps the invariant in
every program. -/
theorem createStepAgrees : CreateStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store es w x d n hfrom hp hm hfr hres
  obtain ⟨mc, e, made, left⟩ := create_machine hfrom hp hm hfr hres
  obtain ⟨here, others⟩ := strand_after left hfrom.2.2.1
    ((create_strands made).trans (Machine.afterRow_strands m s store es)) rfl
  have hr : m'.record = m.record := by
    rw [left]
    exact (create_ok_record made).trans (Machine.afterRow_record m s store es)
  have real := hfrom.1.1
  obtain ⟨run, frame, callersAgree⟩ := frames_before hfrom hp hm hfr
  have rest := createKeepsSuspended C P Ty R m m' s st f callers store es w x d n hfrom hp hm hfr hres
    (suspendedFramesAgree C P Ty R m s st f callers store es _ hfrom.1 run hfr frame callersAgree
      hfrom.2.2.2.2.2 hres)
  have written := WaitingCreate.step_of hfrom run hfr hres
  have fresh := WaitingCreate.unheld hfrom.1 hfrom.2.2.1 f.origin
  generalize (f.origin, (m.counts f.origin).creations) = o at written fresh
  obtain ⟨fn, j, b, input, point, hb, state, before⟩ := frame
  obtain ⟨g, i, hg, rz⟩ := realizes_at real run
  rw [point] at hg
  obtain ⟨eg, ei⟩ := Prod.mk.inj (Option.some.inj hg)
  subst g i
  have res := hres
  unfold Realized.result at res
  rw [res] at rz
  obtain ⟨c, input', node, hnode, acts, _⟩ := stepRealizes_ok rz
  obtain ⟨b', hb', hi, hn, rfl⟩ := nodeAt?_some hnode
  rw [hb] at hb'
  cases hb'
  rw [Realized.ins_of_stateAt hb state] at hi
  cases hi
  have form := formed_at real.2.1 hb (Realized.ins_of_stateAt hb state) hn
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨⟨name, src, stateTy, last, hd⟩, k, next, edge⟩ := next_of_create hn acts.2
  obtain ⟨_, pass⟩ := Joins.final_pass real.1 real.2.1 hb
  have out := Realized.outAt_of (R := R) hb (pass.atNode (List.getElem?_eq_some_iff.mp hn).1).after
  have straight := ordinary form last
  have after : frameAgrees R.tc (R.val m f) store (m.afterRow s store es).trace (R.rootTy st.frames store) b
      f.act [d] [] _ = true :=
    rowEventsAgreeShared C P Ty R m s st f fn j b node input _ store es _ hfrom.1 run point hb hn
    straight state out before (Realized.shares_of_running hfrom.2.2.2.2.1 run point hb state)
    hfrom.2.2.2.2.2 hres
  let a := (m.afterRow s store es).originOf s
  let u := store.setRoot (.state o) (some (.owned x))
  let t := (WaitingCreate.stateWritten (m.afterRow s store es) s a o x).trace
  have middle : frameAgrees R.tc (R.val m f) u t (R.rootTy st.frames u) b f.act [d] [] _ = true :=
    WaitingCreate.running_state hfrom.1 run hfr hres fresh point hb hn straight last state out a after
  obtain ⟨ty, dest⟩ := destination (R := R) (callers := callers) (store := m'.store) real point hb hn form
    last state out
  rw [← hfr] at dest
  have own : b.isOwn name = true := by simp [Body.isOwn, dest.decl]
  have types : R.rootTy st.frames m'.store = R.rootTy st.frames u :=
    WaitingCreate.handle_types hfrom.1 run hfr hd point hb own written.stored
  obtain ⟨o', track⟩ : ∃ o', Tracked o' u t := by
    apply tracked_unused
    intro r y ts hy targets
    change (store.setRoot (.state o) (some (.owned x))).root? r = some y at hy
    by_cases eq : r = .state o
    · subst eq
      rw [Store.root?_setRoot_self] at hy
      cases hy
      cases targets
    · rw [Store.root?_setRoot_other _ _ eq] at hy
      obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAfter hfrom.1 run hres _ _ _ hy targets
      refine ⟨i, ?_⟩
      change lastBind (appendEvents (m.afterRow s store es).trace s a
        [.create o, Creation.written ⟨.state o, []⟩]) r = _
      simpa [append_cons, append_nil, last_push, Creation.written] using bound
  have outside : passedRefsOutside u f.act = true := by
    have facts := middle
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at facts
    exact facts.1.2.2.1
  have stored := written.stored
  rw [hd, Place.binding, Store.put_root] at stored
  have install : Installed o' f.act name u m'.store t (.handle o) :=
    ⟨(Option.some.inj stored).symm, track, outside, dest.user⟩
  have trace : m'.trace = t.push ⟨s, Creation.written (Place.binding f.act name), a, false⟩ := by
    rw [← hd]
    exact written.trace.trans (WaitingCreate.append_one _ _ _ _)
  rw [hd, ← types] at middle
  refine next_agrees hfrom run hfr hr here others point hb next ?_ rest
  intro a' ha' carried
  exact edgeKeepsAgreement C P Ty R fn j k b node _ a' _ _ _ _ _ _ [] [] real.1 real.2.1 hb hn edge out ha' carried
    (install.agrees dest.toReceiver (by simp [fitsTy, fitsF, dest.handle]) dest.whole middle s a trace)

end Kernel
