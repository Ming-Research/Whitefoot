import Whitefoot.OwnProofs.CallHistory
import Whitefoot.OwnProofs.KeySetCalls

/-!
# Part L4, block F, part 3 (#930): the caller waits on its call

The caller's resume edge uses the settled pass of block E. The state at that
edge asks the callee's possible writes to be covered and to spare what the
caller holds, which the comparison at the call gives. The last section
projects the call onto the callee's entries (#1612).
-/

namespace Kernel

open CallAccess (callActuals earlierAccesses argumentStart)
open StructuralRow (param_decl split_last single_not_range)

variable {C P Ty : Type}

/-! ## The caller's resume edge -/

theorem accepted_last_event [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {e : Ev Ty} (ha : accepted tc pr prog = true)
    (hn : nodeAt? tc prog pr fn j = some (c, a, node)) (he : node.evs.getLast? = some e) :
    (evStep c (stateBeforeLast c a node.evs) e).2 = [] :=
  event_not_rejected ha hn node.evs.dropLast e [] (split_last he)

private theorem typed_callee [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {fn fa : Nat} {b : Body Ty} {e : Ev Ty} {ws : List (RPlace Ty)}
    (ht : evTyped tc prog fn b e = true) (hc : e.callee = some (fa, ws)) :
    ∃ cb, prog[fa]? = some cb := by
  cases hb : prog[fa]? with
  | some cb => exact ⟨cb, rfl⟩
  | none =>
    cases e with
    | call f as writes d tail =>
      cases tail <;> simp [Ev.callee] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp [evTyped, hb] at ht
    | update p f as writes =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp [evTyped, hb] at ht
    | _ => cases hc

/-- A node whose last event calls and resumes makes no self-tail call: only
scope exits come after one (`tailCallEnds`), and that event is neither. -/
private theorem call_no_tail [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
    (hf : nodeFormed c a node.evs = true) (he : node.evs.getLast? = some e)
    (hcall : e.callee = some (fa, ws)) : node.evs.any Ev.isTailCall = false := by
  have ends : tailCallEnds node.evs = true := by
    cases h : tailCallEnds node.evs with
    | true => rfl
    | false => simp [nodeFormed, h] at hf
  refine no_tail_of_ends ?_ ?_ ends he
  · cases e with
    | call f x w y tail => cases tail <;> simp_all [Ev.callee, Ev.isTailCall]
    | _ => rfl
  · cases e with
    | scopeExit _ => simp [Ev.callee] at hcall
    | _ => rfl

theorem edge_lt [DecidableEq Ty] {tc : TypeCells Ty} {prog : OwnProgram Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn j k : Nat} {b : Body Ty} {node : Node Ty}
    (hf : programFormed tc pr prog = true) (hb : prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (hedge : k ∈ node.succ ∨ node.back = some k) :
    k < b.nodes.length := by
  simp only [programFormed, Bool.and_eq_true] at hf
  have he := List.all_eq_true.mp hf.1.1.1.2 b (List.mem_of_getElem? hb)
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  unfold Body.edgesFormed at he
  have h := List.all_eq_true.mp he j (List.mem_range.mpr hj)
  simp only [hn, Bool.and_eq_true] at h
  replace h := h.1
  rcases hedge with hs | hs
  · have hh := List.all_eq_true.mp h.1 k hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    exact hh.2
  · have hh := h.2
    rw [hs] at hh
    exact Nat.lt_of_le_of_lt (of_decide_eq_true hh) hj

section
variable [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
  {store : Store} {evs : List RowEvent} {entry resume : P}
  {args : List (String × Held)} {dests : List Place}

theorem pass_last {c : Ctx Ty} {a : AState Ty} {es : List (Ev Ty)} {e : Ev Ty}
    (he : es.getLast? = some e) :
    (passEvents c a es).1 = (evStep c (stateBeforeLast c a es) e).1 := by
  conv =>
    lhs
    rw [Joins.passEvents_fst, split_last he, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

theorem Realized.ReachedWith.edgeStates {fn j k : Nat} {b : Body Ty} {node : Node Ty}
    {a : AState Ty} {e : Ev Ty}
    {K : Machine P → Prop} (h : R.ReachedWith K m) (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) (he : node.evs.getLast? = some e)
    (hed : k ∈ node.succ ∨ node.back = some k) :
    let c := ctxAt R.tc (R.pr fn) b j
    let o := (evStep c (stateBeforeLast c a node.evs) e).1
    ∃ u, R.outAt fn j = some o ∧ R.stateAt fn k = some u ∧
      Joins.Transfer k (o.atHeader k (reboundAt b k)) u := by
  obtain ⟨_, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hb
  have hj := (List.getElem?_eq_some_iff.mp hn).1
  have hk := edge_lt h.1.2.1 hb hn hed
  have eq := Option.some.inj (Option.some.inj
    ((pass.atNode hj).before.symm.trans (Realized.ins_of_stateAt hb ha)))
  have ho := (pass.atNode hj).after
  simp only [Joins.output, eq, hn, Option.getD_some, pass_last he] at ho
  have hu := (pass.atNode hk).before
  exact ⟨_, Realized.outAt_of (R := R) hb ho, Realized.stateAt_of (R := R) hb hu,
    Joins.edge_transfer pass h.1.2.1 hb hn hed (by rw [ho]; rfl) hu⟩

omit [Code C P] in
/-- A parameter's entry location as a loop head at node zero takes it. -/
private theorem entry_header_targets {b : Body Ty} {y : Holder Ty} (rb : List String)
    (hy : y ∈ (entryState b).holders) :
    ∃ x, y.name = x ∧ (Loc.path ⟨.refParam x, []⟩ : Loc Ty) ∈ (Holder.atHeader 0 rb y).targets := by
  obtain ⟨x, _, _, rfl⟩ := entry_holder hy
  refine ⟨x, rfl, ?_⟩
  unfold Holder.atHeader
  split
  · exact List.mem_eraseDups.mpr (by simp [Loc.atHeader, RPlace.atHeader, headerSteps])
  · simp

omit [Code C P] in
/-- At a callee's entry its valuation is the same on both sides of the
entry into node zero. A variable a loop at node zero may rebind starts
from its parameter's entry location, which the frame agreement makes
select what the parameter holds. -/
private theorem entry_carried {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace : History}
    {rt : Root → Option Ty} {b : Body Ty} {act : ActId} {a : AState Ty} {rb : List String}
    (ht : Joins.Transfer 0 ((entryState b).atHeader 0 rb) a)
    (hf : frameAgrees tc val store trace rt b act [] [] (entryState b) = true) :
    CapturesCarried tc rb a val val store act := by
  intro g hg hv
  refine ⟨fun _ _ => ?_, fun _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩⟩
  obtain ⟨y, hy, hn, hyv, hret⟩ := ht.refs g hg hv
  obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
  rw [Holder.atHeader_invalid] at hyv
  rw [Holder.atHeader_name] at hn
  obtain ⟨x, hx, hmem⟩ := entry_header_targets rb hy0
  have h0 := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hf).2 y0 hy0
  simp only [hyv, Option.isSome_none, Bool.false_or] at h0
  unfold holderSelected
  rw [← hn]
  split at h0
  · rename_i held hheld
    rw [hheld]
    split at h0
    · rename_i ts hts
      simp only [hts]
      obtain ⟨l, hl, hloc⟩ := List.any_eq_true.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h0).1).1).1
      obtain ⟨_, _, _, rfl⟩ := entry_holder hy0
      simp only [List.mem_singleton] at hl
      subst hl
      have has : Joins.Has (fun l => Joins.Resolved l ∧ locHolds tc val store act l ts held.base = true)
          (Holder.atHeader 0 rb _).targets :=
        ⟨_, hmem, fun _ hs => by simp [Loc.known] at hs, by simpa [← hx] using hloc⟩
      obtain ⟨l', hl', _, hh⟩ := hret.1 (Joins.stable_holds tc val store act ts held.base) has
      exact List.any_eq_true.mpr ⟨l', hl', hh⟩
    · cases h0
  · cases h0

/-- A callee's first node can itself be a loop head. Its state keeps each
valid holder's entering target, with unchanged binding liveness. -/
theorem Realized.ReachedWith.atEntry {fn : Nat} {b : Body Ty} {frames : List (Frame P)}
    {K : Machine P → Prop} (h : R.ReachedWith K m) (hn : R.nodeOf f.point = some (fn, 0)) (hb : R.prog[fn]? = some b)
    (hj : 0 < b.nodes.length)
    (hf : frameAgrees R.tc (R.val m' f) m'.store m'.trace (R.rootTy frames m'.store) b f.act
      [] [] (entryState b) = true) : R.FrameAgreesAt m' frames f [] [] := by
  obtain ⟨_, pass⟩ := Joins.final_pass h.1.1 h.1.2.1 hb
  have ha := Realized.stateAt_of (R := R) hb (pass.atNode hj).before
  have ht := Joins.entry_transfer hj (Realized.ins_of_stateAt hb ha)
  have hg := Joins.entry_good (allow := fun _ => True) b (fun _ => trivial)
  exact ⟨fn, 0, b, _, hn, hb, ha, ht.agrees hg (entry_carried ht hf) hf⟩

/-- Read both halves of realization at the body and input state
already identified by the running frame. -/
theorem Realized.StepFrom.realizedNode {fn j : Nat} {b : Body Ty} {a : AState Ty}
    {ctl : Control P} (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs ctl) (hfn : R.nodeOf f.point = some (fn, j))
    (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    ∃ node, b.nodes[j]? = some node ∧
      nodeFormed (ctxAt R.tc (R.pr fn) b j) a node.evs = true ∧
      controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
        node.evs store f.act ctl = true ∧
      stepLeaves (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) m.store f.act
        (rowStoreBefore R.code m st f) a node store evs ctl = true := by
  obtain ⟨c, a', node, hat, hacts, hleaves⟩ := stepRealizes_ok (h.realizesRow hp hm hs hr hfn)
  obtain ⟨b', hb', hin, hn, rfl⟩ := nodeAt?_some hat
  have heq := Option.some.inj (hb'.symm.trans hb)
  subst b'
  have heq := Option.some.inj (Option.some.inj (hin.symm.trans (Realized.ins_of_stateAt hb ha)))
  subst a'
  simp only [stepActs, Bool.and_eq_true] at hacts
  exact ⟨node, hn, nodeFormed_of_programFormed h.1.1.2.1 hat, hacts.2, hleaves⟩

/-- The resume edge allows the same pending result as the row. Keep the
edge's source state, since the resume node can be a loop head, whose
state a loop's later arrivals also give. -/
private theorem Realized.StepFrom.resumeAlong {fn j k : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty} {e : Ev Ty} (h : R.StepFrom m s st m')
    (hrow : RowEventsAgreeShared)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (he : node.evs.getLast? = some e)
    (ha : R.stateAt fn j = some a)
    (hag : frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store)
      b f.act [] [] a = true) (hed : k ∈ node.succ ∨ node.back = some k) :
    let c := ctxAt R.tc (R.pr fn) b j
    let o := (evStep c (stateBeforeLast c a node.evs) e).1
    ∃ u, R.outAt fn j = some o ∧ R.stateAt fn k = some u ∧
      Joins.Transfer k (o.atHeader k (reboundAt b k)) u ∧
      frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
        (R.rootTy st.frames store) b f.act dests [] o = true := by
  intro c o
  obtain ⟨u, ho, hu, tr⟩ := h.1.edgeStates hb hn ha he hed
  have row := hrow C P Ty R m s st f fn j b node a o store evs (.call entry args dests resume)
    h.1 (h.running hp hm hs) hfn hb hn ha ho hag
    (Realized.shares_of_running h.2.2.2.2.1 (h.running hp hm hs) hfn hb ha) h.2.2.2.2.2.1 hr
  simp only [Control.pendingDest, Control.releasedPlaces] at row
  refine ⟨u, ho, hu, tr, ?_⟩
  rw [h.strandId]
  exact row

/-- At the resume edge, before installing the arguments, the caller's
state after the row already agrees except at the result destination. The
valuation is that of the calling frame before the step. -/
theorem Realized.StepFrom.callResume (h : R.StepFrom m s st m')
    (hrow : RowEventsAgreeShared)
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) :
    ∃ fn j b node a k u fa e ws,
      R.nodeOf f.point = some (fn, j) ∧ R.prog[fn]? = some b ∧ b.nodes[j]? = some node ∧
      R.stateAt fn j = some a ∧ R.nodeOf resume = some (fn, k) ∧
      (k ∈ node.succ ∨ node.back = some k) ∧ R.stateAt fn k = some u ∧
      R.nodeOf entry = some (fa, 0) ∧ node.evs.getLast? = some e ∧ e.callee = some (fa, ws) ∧
      args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [] ∧
      callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a
        node.evs evs (.call entry args dests resume) = true ∧
      (let c := ctxAt R.tc (R.pr fn) b j
       let o := (evStep c (stateBeforeLast c a node.evs) e).1
       R.outAt fn j = some o ∧ Joins.Transfer k (o.atHeader k (reboundAt b k)) u ∧
         frameAgrees R.tc (R.val m f) store (m.afterRow st.id store evs).trace
           (R.rootTy st.frames store) b f.act dests [] o = true) := by
  obtain ⟨fn, j, b, a, hfn, hb, ha, hag⟩ := (h.beforeRow hp hm hs).1
  obtain ⟨node, hn, _, hc, hl⟩ := h.realizedNode hp hm hs hr hfn hb ha
  obtain ⟨k, fa, e, ws, hk, hed, hentry, he, hcall, hnames⟩ :=
    callEdge (R := R) (m := m) (f := f) hn hc
  obtain ⟨u, ho, hu, tr, out⟩ := h.resumeAlong hrow hp hm hs hr hfn hb hn he ha hag hed
  exact ⟨fn, j, b, node, a, k, u, fa, e, ws, hfn, hb, hn, ha, hk, hed, hu,
    hentry, he, hcall, hnames, (stepLeaves_parts hl).callArgsMatch, ⟨ho, tr, out⟩⟩

/-- Read the shared event check at the call. The state used by the
comparison must be the one after the preceding events of this node. -/
theorem atLastEvent {fn j : Nat} {b : Body Ty} {node : Node Ty}
    {a : AState Ty} {e : Ev Ty}
    {ok : Nat → Body Ty → Ctx Ty → AState Ty → Ev Ty → Bool}
    (hg : programEvsAll R.tc R.pr R.prog ok = true) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e) :
    let c := ctxAt R.tc (R.pr fn) b j
    ok fn b c (stateBeforeLast c a node.evs) e = true := by
  let c := ctxAt R.tc (R.pr fn) b j
  let step := fun (z : Bool × AState Ty) (d : Ev Ty) =>
    (z.1 && ok fn b c z.2 d, (evStep c z.2 d).1)
  have state (ds : List (Ev Ty)) (z : Bool × AState Ty) :
      (ds.foldl step z).2 = ds.foldl (fun s d => (evStep c s d).1) z.2 := by
    induction ds generalizing z with
    | nil => rfl
    | cons d ds ih => exact ih (step z d)
  unfold programEvsAll at hg
  have hf := List.all_eq_true.mp hg fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
  simp only [hb] at hf
  have hj := List.all_eq_true.mp hf j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  simp only [Realized.ins_of_stateAt hb ha, hn, Option.bind_some, id] at hj
  change (node.evs.foldl step (true, a)).1 = true at hj
  rw [split_last he, List.foldl_append, List.foldl_cons, List.foldl_nil] at hj
  have ht := (Bool.and_eq_true_iff.mp hj).2
  change ok fn b c (node.evs.dropLast.foldl step (true, a)).2 e = true at ht
  rw [state] at ht
  exact ht

theorem Realized.ReachedWith.comparedRows {K : Machine P → Prop} (h : R.ReachedWith K m)
    {fn j fa : Nat} {b cb : Body Ty} {node : Node Ty} {a : AState Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)} {written : List (Arg Ty)} {off : Nat}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e) (hcb : R.prog[fa]? = some cb)
    (hrow : e.calledRow R.prog = some (substRow cb written off, ws)) :
    let c := ctxAt R.tc (R.pr fn) b j
    (∀ d ∈ cb.row, ∃ t, (d.path.param, t, BindMode.ref) ∈ cb.params) ∧
      ComparedRows c (stateBeforeLast c a node.evs) cb written off := by
  obtain ⟨_, hform, _, _, _, _, _, hcomp, _⟩ := h.1
  constructor
  · have hparams : rowsOnRefParams R.prog = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hform).2).1
    intro d hd
    exact rowParameter hparams (List.mem_of_getElem? hcb) hd
  · unfold refArgsApart at hcomp
    have hall := atLastEvent (R := R) hcomp hb hn ha he
    simp only [hrow] at hall
    intro i p j' k q hi hj hne l hl r hr
    have hw := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hall).2 (i, .writes, p) hi
    simp only [show (RowCat.writes != .writes) = false from rfl, Bool.false_or] at hw
    have hp := List.all_eq_true.mp hw (j', k, q) hj
    simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_or] at hp
    have hd := List.all_eq_true.mp (List.all_eq_true.mp hp l hl) r hr
    simpa [overlapsLoc] using hd

theorem Realized.ReachedWith.comparedArguments {K : Machine P → Prop} (h : R.ReachedWith K m)
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a) :
    nodeArgsApart (ctxAt R.tc (R.pr fn) b j) a node.evs = true := by
  have hg := h.1.2.2.1
  unfold programArgsApart at hg
  have hf := List.all_eq_true.mp hg fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
  simp only [hb] at hf
  have hj := List.all_eq_true.mp hf j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  simpa only [ctxAt, Realized.ins_of_stateAt hb ha, hn, Option.bind_some, id] using hj

/-- When a call passes a reference rooted at its own result binding,
the previous value has to fit even though the result has yet to arrive.
The argument comparison preserves occupancy, and the result-landing
rule makes the live binding primitive, so `pendingFit` checks its shape.
This applies to a reference passed through a holder too. -/
private theorem callResultArgumentFit (d : RowDone C P Ty)
    {fa : Nat} {actuals : List (Arg Ty)} {writes : List (RPlace Ty)} {names : List String} {name : String}
    {t : Ty} {p : RPlace Ty} {l : Loc Ty}
    (last : d.node.evs.getLast? = some (.call fa actuals writes names false))
    (pending : d.ctl.pendingDest = names.map (Place.binding d.f.act)) (mem : name ∈ names)
    (decl : d.b.decl? name = some (t, .own))
    (live : name ∈ (stateBeforeLast d.context d.input d.node.evs).live)
    (passed : Arg.ref p ∈ actuals)
    (loc : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (root : l.root = .binding name) :
    holdsFitExcept d.R.tc d.store t (Place.binding d.f.act name) [] = true := by
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  obtain ⟨pairs, empty⟩ := lastCallChecks formed apart last (fn := fa) (ws := writes) rfl
  have notTaken := notMoved pairs empty passed loc root
  have tail := call_no_tail formed last (fa := fa) (ws := writes) rfl
  have present := Occupancy.present_at_call d (split_last last) tail live notTaken
  have land : resultsLandDead d.R.tc d.R.pr d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).1).2
  unfold resultsLandDead at land
  have site := atLastEvent (R := d.R) land d.body d.atNode d.state last
  have alive := List.contains_iff_mem.mpr live
  have prim : d.R.tc.primitive t = true := by
    change name ∈ (stateBeforeLast (ctxAt d.R.tc (d.R.pr d.fn) d.b d.j) d.input d.node.evs).live at live
    simpa [live, decl] using List.all_eq_true.mp site name mem
  have checked := (stepLeaves_parts d.toRowWhole.stepChecks.2).pendingFit
  have hd : d.context.body.decl? name = some (t, .own) := decl
  have hp : d.context.tc.primitive t = true := prim
  rw [show d.toRowRun.ctl.pendingDest = _ from pending] at checked
  simp only [pendingFit, last] at checked
  have one := List.all_eq_true.mp checked _ (mem_zip_map (Place.binding d.f.act) mem)
  simp only [alive, Bool.not_true, Bool.false_or, hd, Option.any, hp, List.all_eq_true] at one
  have fit := one _ (List.mem_singleton_self _)
  cases hg : d.store.get? (Place.binding d.f.act name) with
  | none => simp [Store.holds, hg] at present
  | some x =>
    cases x with
    | ref | range => simp [hg] at fit
    | owned v =>
      rw [hg] at fit
      simpa [holdsFitExcept, exemptUnder, hg, fitsTyExcept, fitsTy] using
        (show fitsTy d.R.tc t v = true from fit)

theorem Realized.ReachedWith.attributedWrites {K : Machine P → Prop} (h : R.ReachedWith K m)
    {fn j : Nat} {b cb : Body Ty} {node : Node Ty} {a : AState Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)} {written : List (Arg Ty)} {off : Nat}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e)
    (hrow : e.calledRow R.prog = some (substRow cb written off, ws)) :
    let c := ctxAt R.tc (R.pr fn) b j
    AttributedWrites c (stateBeforeLast c a node.evs) cb written off ws := by
  obtain ⟨_, _, _, _, _, hc, hw, _⟩ := h.1
  unfold rowsCover at hc
  have hall := atLastEvent (R := R) (Bool.and_eq_true_iff.mp hc).2 hb hn ha he
  have cover := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hall).1).2
  have body := List.all_eq_true.mp hw b (List.mem_of_getElem? hb)
  have events := List.all_eq_true.mp body node (List.mem_of_getElem? hn)
  have paths := List.all_eq_true.mp events e (Ev.mem_of_getLast? he)
  simp only [hrow] at cover paths
  intro c i p hp
  refine ⟨?_, fun l hl => ?_⟩
  · have hm := List.all_eq_true.mp (Bool.and_eq_true_iff.mp paths).2
    refine List.contains_iff_mem.mp (hm p ?_)
    exact List.mem_filterMap.mpr ⟨(i, .writes, p), hp, by simp⟩
  · have hu := List.all_eq_true.mp cover (i, .writes, p) hp
    have entry := List.all_eq_true.mp hu l hl
    exact underRow_of_entry entry

/-- The caller's structural entries cover each structural substituted write
(`structuralWritesCovered`). -/
private theorem Realized.ReachedWith.attributedStructural {K : Machine P → Prop} (h : R.ReachedWith K m)
    {fn j : Nat} {b cb : Body Ty} {node : Node Ty} {a : AState Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)} {written : List (Arg Ty)} {off : Nat}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e)
    (hrow : e.calledRow R.prog = some (substRow cb written off, ws)) :
    let c := ctxAt R.tc (R.pr fn) b j
    ∀ i p, (i, RowCat.writes, p) ∈ substRow cb written off → b.structural R.tc p = true →
      ∀ l ∈ resolve (stateBeforeLast c a node.evs) p,
        underRow R.tc c.proves (b.structuralRow R.tc).row true l = true := by
  obtain ⟨_, _, _, _, _, hc, _⟩ := h.1
  unfold rowsCover at hc
  have parts := (Bool.and_eq_true_iff.mp hc).1
  unfold structuralWritesCovered at parts
  have hall := atLastEvent (R := R) parts hb hn ha he
  have cover := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hall).1).2
  simp only [hrow] at cover
  intro c i p hp structural l hl
  have hu := List.all_eq_true.mp cover (i, .writes, p) hp
  have write : (RowCat.writes != .writes) = false := by decide
  simp only [write, structural, Bool.not_true, Bool.false_or] at hu
  exact List.all_eq_true.mp hu l hl

/-- What allows a write of the callee: a write of the waiting activation that
covers it, a root in that activation, or a statement open there for a write in
the state of an object. -/
private theorem coverHeld_source {act : ActId} {opened : Bool} {ws : List Place} {q : Place}
    (h : (∃ p ∈ ws, p.covers q = true) ∨ (∃ x, q.root = .binding act x) ∨
      (∃ o, q.root = .state o) ∧ opened = true) : coverHeld act opened ws q = true := by
  unfold coverHeld
  rcases h with found | ⟨x, hr⟩ | ⟨⟨o, hr⟩, rfl⟩
  · exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr found))
  · simp [hr]
  · simp [hr]

/-- A write at `q` ends none of `refs`: it is strictly above no place one
selects, and at or above no range's base and no key set. -/
private theorem protectHeld_of {refs : List Held} {q : Place}
    (h : ∀ w ∈ refs, (∀ p ∈ w.targets.getD [], machineRel.properPrefix q p = false) ∧
      (∀ p, w.base = some p → q.covers p = false) ∧ ∀ p ∈ w.selectors, q.covers p = false) :
    protectHeld refs q = true := by
  unfold protectHeld
  apply List.all_eq_true.mpr
  intro w hw
  obtain ⟨ht, hbase, keys⟩ := h w hw
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mpr (fun p hp => by simp [ht p hp]), ?_⟩, ?_⟩
  · cases hbp : w.base with
    | none => rfl
    | some p => simp [hbase p hbp]
  · rw [Bool.not_eq_true']
    exact List.any_eq_false.mpr fun p hp => by simp [keys p hp]

/-- The actual node and resume edge witness the call link. The caller's
write entries and valid holders are read in the row's store. Only the
callee's entry targets need the new bindings. -/
private theorem waitsAtCall {fn j k fa : Nat} {b cb : Body Ty} {node : Node Ty}
    {u : AState Ty} {e : Ev Ty} {ws : List (RPlace Ty)}
    {act fresh : ActId} {args : List (String × Held)} {dests : List Place}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (hed : k ∈ node.succ ∨ node.back = some k) (hu : R.stateAt fn k = some u)
    (he : node.evs.getLast? = some e) (hcall : e.callee = some (fa, ws))
    (hcb : R.prog[fa]? = some cb) (ha : act.2 < fresh.2)
    (sep : (writeEntryPlaces (bindArgs store fresh args) cb fresh).all
      (apartFromDest (protectedDest R.tc b act dests)) = true)
    (hcov : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) cb fresh,
      coverHeld act (b.openBinder k).isSome (writeEntryPlaces store b act) q = true)
    (hstr : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) (cb.structuralRow R.tc) fresh,
      coverHeld act (b.openBinder k).isSome (writeEntryPlaces store (b.structuralRow R.tc) act) q = true)
    (hprot : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) (cb.structuralRow R.tc) fresh,
      ∀ z ∈ u.holders, z.invalid = none → ∀ w, store.root? (.binding act z.name) = some w →
        (∀ p ∈ w.targets.getD [], machineRel.properPrefix q p = false) ∧
        (∀ p, w.base = some p → q.covers p = false) ∧ ∀ p ∈ w.selectors, q.covers p = false)
    (hlive : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) cb fresh,
      ∀ x, q.root = .binding act x → x ∈ u.live) :
    waitsHeld R.tc R.prog R.pr (bindArgs store fresh args) fn k act fa fresh dests = true := by
  have view := BelowView.bind store fresh args
  simp only [waitsHeld, hb, hcb, Realized.ins_of_stateAt hb hu, Option.bind_some, id,
    waitingRefs, view.writes ha, view.binding ha, Bool.and_eq_true]
  refine ⟨List.any_eq_true.mpr ?_,
    List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
  · refine ⟨j, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1, ?_⟩
    have edge : (node.succ.contains k || node.back == some k) = true := by simpa using hed
    simp only [hn, edge, Bool.true_and, he]
    cases e with
    | call callee actuals writes dest tail =>
      cases tail with
      | true => cases hcall
      | false => exact beq_iff_eq.mpr (Prod.mk.inj (Option.some.inj hcall)).1
    | update => exact beq_iff_eq.mpr (Prod.mk.inj (Option.some.inj hcall)).1
    | _ => cases hcall
  · intro q hq
    simp only [WaitingView.allows, liveHeld, Bool.and_eq_true]
    refine ⟨⟨hcov q hq, ?_⟩, List.all_eq_true.mp sep q hq⟩
    cases eq : q.root with
    | binding a x =>
      by_cases hx : a = act
      · subst a
        simp [hlive q hq x eq]
      · simp [hx]
    | _ => rfl
  · intro q hq
    simp only [WaitingView.allowsStructural, Bool.and_eq_true]
    refine ⟨hstr q hq, protectHeld_of fun w hw => ?_⟩
    obtain ⟨z, hz, hx⟩ := List.mem_filterMap.mp hw
    cases hi : z.invalid with
    | some => simp [hi] at hx
    | none =>
      have found : store.root? (.binding act z.name) = some w := by simpa [hi] using hx
      exact hprot q hq z hz hi w found

/-- An ordinary call's result goes to a whole owned binding. A place written there
would make that binding live before the call, so the result-landing check
permits it only for a primitive. -/
theorem Realized.Reached.landApart (h : R.Reached m) {fn j fa : Nat} {b cb : Body Ty} {node : Node Ty}
    {a : AState Ty} {actuals : List (Arg Ty)} {writes : List (RPlace Ty)} {names : List String} {name : String}
    {act : ActId}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some (.call fa actuals writes names false)) (mem : name ∈ names)
    (hcb : R.prog[fa]? = some cb) {q : Place}
    (live : ∀ x, q.root = .binding act x →
      x ∈ (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs).live) :
    apartFromDest (protectedDest R.tc b act [Place.binding act name]) q = true := by
  have typed := typed_last_event h.1.2.2.2.1 hb hn he
  obtain ⟨t, decl⟩ : ∃ t, b.decl? name = some (t, .own) := by
    obtain ⟨i, hi⟩ := List.getElem?_of_mem mem
    obtain ⟨t, _, decl⟩ := evTyped_dest_at typed hcb hi
    exact ⟨t, decl⟩
  have land : resultsLandDead R.tc R.pr R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.1.2.1).1).2
  unfold resultsLandDead at land
  have site := List.all_eq_true.mp (atLastEvent (R := R) land hb hn ha he) name mem
  cases prim : R.tc.primitive t with
  | true => simp [protectedDest, Place.binding, decl, prim, apartFromDest]
  | false =>
    have ne : q.root ≠ .binding act name := by
      intro root
      have held := live name root
      simp [decl, prim, held] at site
    simp [protectedDest, Place.binding, decl, prim, apartFromDest, Place.overlaps, Place.covers, ne, Ne.symm ne]

/-- The destination of a call is apart from what the callee may write
(`landApart`). For an update use the comparison at this push, even at a shared
resume point. -/
private theorem Realized.StepFrom.callDestination {fn j fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a : AState Ty} {e : Ev Ty} {ws : List (RPlace Ty)} {fresh : ActId}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e) (hc : e.callee = some (fa, ws))
    (hcb : R.prog[fa]? = some cb) (hen : R.nodeOf entry = some (fa, 0))
    (ctrl : controlMatches (ctxAt R.tc (R.pr fn) b j) fn R.prog R.nodeOf (R.val m f) a
      node.evs store f.act (.call entry args dests resume) = true)
    (updates : ∀ u : UpdatePush R,
      (writeEntryPlaces u.after.store u.body u.callee.act).all (apartFromDest [u.dest]) = true)
    (bound : m'.store = bindArgs store fresh args)
    (pushed : ∃ x, m'.strand? s = some x ∧ x.frames =
      { point := entry, act := fresh, dests, origin := f.origin } :: { f with point := resume } :: fs)
    (live : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) cb fresh,
      ∀ name, q.root = .binding f.act name →
        name ∈ (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs).live) :
    (writeEntryPlaces (bindArgs store fresh args) cb fresh).all
      (apartFromDest (protectedDest R.tc b f.act dests)) = true := by
  unfold controlMatches at ctrl
  generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = z at ctrl
  obtain ⟨rels, ends⟩ := z
  cases e with
  | call i actuals writes name tail =>
    cases tail with
    | true => cases hc
    | false =>
      have eq : i = fa := (Prod.mk.inj (Option.some.inj hc)).1
      subst i
      simp only [he, Bool.and_eq_true] at ctrl
      have hd := beq_iff_eq.mp ctrl.2.1.2
      subst hd
      refine List.all_eq_true.mpr fun q hq => List.all_eq_true.mpr fun x hx => ?_
      obtain ⟨mem, kept⟩ := List.mem_filter.mp hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp mem
      exact List.all_eq_true.mp (h.1.landApart hb hn ha he hy hcb (fun x root => live q hq x root)) _
        (List.mem_filter.mpr ⟨List.mem_singleton_self _, kept⟩)
  | update target i actuals writes =>
    have eq : i = fa := (Prod.mk.inj (Option.some.inj hc)).1
    subst i
    simp only [he, Bool.and_eq_true] at ctrl
    have hq := ctrl.2.2
    obtain ⟨d, rfl⟩ : ∃ d, dests = [d] := by
      rcases dests with _ | ⟨d, _ | ⟨_, _⟩⟩
      · simp at hq
      · exact ⟨d, rfl⟩
      · simp at hq
    have lookup : nodeAt? R.tc R.prog R.pr fn j =
        some (ctxAt R.tc (R.pr fn) b j, a, node) := by
      simp [nodeAt?, hb, Realized.ins_of_stateAt hb ha, hn, ctxAt]
    let push : UpdatePush R :=
      ⟨m, m', s, st, f, fs, store, evs,
        { point := entry, act := fresh, dests := [d], origin := f.origin },
        args, d, resume, fn, j, fa, ctxAt R.tc (R.pr fn) b j, a, node, cb, target,
        actuals, writes, h, hp, hm, hs, hfn, lookup, he, hr, hen, hcb, pushed, rfl⟩
    have sep : (writeEntryPlaces m'.store cb fresh).all (apartFromDest [d]) = true :=
      updates push
    rw [bound] at sep
    refine List.all_eq_true.mpr fun q hq => ?_
    have one := List.all_eq_true.mp sep q hq
    unfold apartFromDest at one
    unfold apartFromDest protectedDest
    exact List.all_eq_true.mpr fun x hx => List.all_eq_true.mp one x (List.mem_filter.mp hx).1
  | _ => cases hc

/-- In the state before a node's last event, every location of a valid
holder rooted at a local binding names a binding the state holds live: the
settled pass gives it on entry to the node (`LiveTargets.pass_live`, #1013),
and every event before the last keeps it (`LiveTargets.TargetsLive.events`). -/
theorem Realized.ReachedWith.targetsBeforeLast {K : Machine P → Prop} (h : R.ReachedWith K m) {fn j : Nat} {b : Body Ty}
    {node : Node Ty} {a : AState Ty} (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node)
    (ha : R.stateAt fn j = some a) :
    LiveTargets.TargetsLive (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) := by
  obtain ⟨hacc, hform, _, htyped, _⟩ := h.1
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp hn
  obtain ⟨ex, hp⟩ := Joins.final_pass hacc hform hb
  have ins := Realized.ins_of_stateAt hb ha
  have eqi := Option.some.inj (Option.some.inj ((hp.atNode hj).before.symm.trans ins))
  have hNF : LiveTargets.NodesFormed R.tc (R.pr fn) R.prog fn b := by
    intro k hk e he
    obtain ⟨nd, hnd⟩ : ∃ nd, b.nodes[k]? = some nd := ⟨_, List.getElem?_eq_getElem hk⟩
    rw [hnd, Option.getD_some] at he
    have hfk := Creation.formed_at hform hb (hp.atNode hk).before hnd
    have hty := callsTyped_at htyped hb (List.mem_of_getElem? hnd) he
    simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at hfk
    exact ⟨hfk.1.2 e he, hfk.1.1.1.1.1.2 e he, hty.1⟩
  have htl := (LiveTargets.pass_live hp hform hb hNF j hj).1
  rw [eqi] at htl
  have hev : ∀ e ∈ node.evs.dropLast, LiveTargets.EvFormed (ctxAt R.tc (R.pr fn) b j) R.prog fn e := by
    intro e he
    have hall := hNF j hj e
    rw [hn, Option.getD_some] at hall
    exact hall (List.dropLast_subset _ he)
  exact htl.events (ctxAt R.tc (R.pr fn) b j) node.evs.dropLast hev

theorem noteClaims_ended : ∀ (accs : List Access) (n : Machine P),
    (n.noteClaims accs).ended = n.ended
  | [], _ => rfl
  | a :: as, n => by
    have ih := noteClaims_ended as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

theorem emit_ended (n : Machine P) (x : StrandId) (ks : List EvKind) :
    (n.emit x ks).ended = n.ended := by
  unfold Machine.emit
  split <;> rfl

/-- A call's step leaves the machine running. -/
theorem Realized.StepFrom.callEnded (h : R.StepFrom m s st m') (hp : st.pending = [])
    (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume)) : m'.ended = none := by
  have hend := (h.running hp hm hs).2.1
  have row : (m.afterRow st.id store evs).ended = m.ended := by
    unfold Machine.afterRow
    rw [noteClaims_ended, emit_ended]
  obtain ⟨n, e, hc, rfl⟩ := h.control hp hm hs hr
  simp only [applyControl] at hc
  cases hc
  simp only [commit, Machine.setStrand, Machine.setCounts, emit_ended, row, hend]

def Realized.StepFrom.callContext (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty} {e : Ev Ty}
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (ho : R.outAt fn j = some (evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) e).1) : RowDone C P Ty := by
  have entryAgrees :
      frameAgrees R.tc (R.val m f) m.store m.trace (R.rootTy st.frames m.store) b f.act [] [] a = true := by
    obtain ⟨fn', j', b', a', hfn', hb', ha', ag⟩ := (h.beforeRow hp hm hs).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hfn'.symm.trans hfn))
    have eb := Option.some.inj (hb'.symm.trans hb)
    subst b'
    have ea := Option.some.inj (ha'.symm.trans ha)
    subst a'
    exact ag
  exact StepRowContext.done
    { R, m, strand := s, st, f, fn, j, b, node, input := a, output := _, store, events := evs,
      ctl := .call entry args dests resume, reached := h.1, running := h.running hp hm hs,
      point := hfn, body := hb, atNode := hn, state := ha,
      out := ho, result := hr, agrees := entryAgrees,
      shared := Realized.shares_of_running h.2.2.2.2.1 (h.running hp hm hs) hfn hb ha
      history := h.2.2.2.2.2.1 }

section

variable {d : RowDone C P Ty} {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)}
  {before now : Store} {prior : List RowEvent} {cb : Body Ty}

/-- An ordinary consumption after target evaluation can be identified
with the source move. Preserve its name for the argument comparison. -/
private theorem CheckedCall.writtenMove
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (x : RowAccess d.toRowRun)
    (lo : argumentStart d.widths d.context (d.captures d.node.evs.dropLast) e ≤
      (RowEvent.accesses x.prior).length) :
    x.before = x.after ∨ ∃ name,
      Arg.own (.use (wholeOf name) .move) ∈ callActuals e ∧
      ownRoot d.context (wholeOf name) = some name ∧
      x.access.place = Place.binding d.f.act name ∧
      x.before.put x.access.place none = some x.after := by
  have start := (CallAccess.bounds (r := d.toRowRun) (split_last last) callee 0).1
  rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee x (Nat.le_trans start lo) with
    read | ⟨index, _⟩ | ⟨p, member, _, take⟩
  · exact .inl read
  · omega
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  have empty := (lastCallChecks formed apart last callee).2
  obtain ⟨t, ty, _⟩ := take.typed
  obtain ⟨name, own, rfl⟩ := h.movedBinding empty member ty
  exact .inr ⟨name, member, own, take.binding, take.put⟩

/-- Reads and the whole-binding moves of written arguments preserve
any root that the static argument check kept out of those moves. -/
theorem CheckedCall.writtenRoot
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (snapshot : d.snapshot (argumentStart d.widths d.context (d.captures d.node.evs.dropLast) e) = some now)
    (root : Root) (avoid : ∀ name, Arg.own (.use (wholeOf name) .move) ∈ callActuals e →
      ownRoot d.context (wholeOf name) = some name → root ≠ .binding d.f.act name) :
    d.store.root? root = now.root? root := by
  obtain ⟨_, limit⟩ := CallAccess.bounds (r := d.toRowRun) (split_last last) callee 0
  obtain ⟨_, _, _, path, _⟩ := d.finalBoundary
  have interval : CallReplay.Interval d (argumentStart d.widths d.context (d.captures d.node.evs.dropLast) e)
      (RowEvent.accesses d.events).length now d.store :=
    ⟨snapshot, path.storeBefore, Nat.le_trans (Nat.le_add_right _ _) limit, Nat.le_refl _⟩
  apply interval.forward (fun u => u.root? root = now.root? root) rfl
  intro x lo _ old
  rcases h.writtenMove (d := d) last callee x lo with read | ⟨name, member, own, atRoot, put⟩
  · exact read ▸ old
  rw [atRoot] at put
  have eq : x.before.setRoot (.binding d.f.act name) none = x.after := Option.some.inj put
  rw [← eq, Store.root?_setRoot_other _ _ (avoid name member own)]
  exact old

/-- For an update, the target's root is unchanged from immediately
after the read or take until the call. The selection at the event
boundary determines which of a holder's possible roots to use. -/
private theorem CheckedCall.updateRoot {p : RPlace Ty} {actuals : List (Arg Ty)}
    {l : Loc Ty} {G : TargetMap} {sel : Sel} {dest : Place}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args actuals 1)
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (snapshot : d.snapshot (argumentStart d.widths d.context (d.captures d.node.evs.dropLast)
      (.update p fa actuals ws)) = some now)
    (member : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (chosen : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l sel)
    (target : dest ∈ sel.places) (held : heldWellFormed before d.f.act = true) :
    d.store.root? dest.root = now.root? dest.root := by
  have callee : (Ev.update p fa actuals ws).callee = some (fa, ws) := rfl
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  have pairs := (lastCallChecks formed apart last callee).1
  refine CheckedCall.writtenRoot (d := d) (e := .update p fa actuals ws) h last callee snapshot dest.root ?_
  intro name move _ localRoot
  have root := localSelectionRoot chosen.resolved chosen.holds target
    (Bool.and_eq_true_iff.mp held).1 localRoot
  have disjoint := updateMoveApart (c := d.context) pairs (q := wholeOf name) move
    _ List.mem_cons_self l member
  exact wholeOverlaps (c := d.context) root disjoint

/-- No event of such a node is a begin. -/
private theorem RowDone.callNoBegin (last : d.node.evs.getLast? = some e)
    (callee : e.callee = some (fa, ws)) : ∀ e' ∈ d.node.evs, ∀ n p guard, e' ≠ .atomicBegin n p guard := by
  intro e' he n p guard eq
  subst eq
  rw [d.toRowRun.atomic_only he] at last
  obtain rfl := Option.some.inj last
  simp [Ev.callee] at callee

/-- The roots have the types at the call that they have before its event. -/
theorem RowDone.callTypesKept (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior) :
    d.R.rootTy d.st.frames d.store = d.R.rootTy d.st.frames before :=
  (RowShares.boundary_types d.toRowContext (callBeginsNothing (d := d) last callee) d.finalBoundary).trans
    (RowShares.boundary_types d.toRowContext (callBeginsNothing (d := d) last callee) cut).symm

/-- The roots keep their types through such a node's row. -/
private theorem spanTypes {i j : Nat} {s u : Store} (noBegin : d.node.beginsAtomic = false)
    (span : CallReplay.Interval d i j s u) :
    d.R.rootTy d.st.frames u = d.R.rootTy d.st.frames s :=
  span.forward (fun t => d.R.rootTy d.st.frames t = d.R.rootTy d.st.frames s) rfl
    fun x _ _ before => (RowShares.access_types d.toRowContext noBegin x).trans before

/-- A reference still held at the call was held before the call's event, with
the same key sets. -/
private theorem RowDone.referenceBefore {root : Root} {held : Held}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (after : d.store.root? root = some held) (ref : held.sel? ≠ none) : before.root? root = some held := by
  refine (RowDone.callSpan (d := d) last callee cut).reference ?_ after ref
  intro a lo _
  rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee a lo with
    read | ⟨_, _, _, _, _, _, _, _, _, take⟩ | ⟨_, _, _, take⟩
  · exact .inl read
  · exact .inr take.put
  · exact .inr take.put

/-- A reference still held at the call was present before the last
event. Neither reading the first operand nor clearing an owned value
can install a new reference. -/
theorem RowDone.holderBefore {root : Root} {y : Sel}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (after : (d.store.root? root).bind Held.sel? = some y) :
    (before.root? root).bind Held.sel? = some y := by
  exact (RowDone.callSpan (d := d) last callee cut).holder (by
      intro a lo _
      rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee a lo with
        read | ⟨_, _, _, _, _, _, _, _, _, take⟩ | ⟨_, _, _, take⟩
      · exact .inl read
      · exact .inr take.put
      · exact .inr take.put) after

/-- The stores before the event, immediately after its first operand
and at the call. The record identifies the old value in the first
store. The written arguments leave the affected root alone. -/
structure UpdateRead (tc : TypeCells Ty) (rt : Root → Option Ty)
    (s t u : Store) (dest : Place) (ty : Ty) (old : Owned) (take : Bool) : Prop where
  read : s.get? dest = some (.owned old)
  first : (take = true ∧ s.put dest none = some t ∧ RowEdit.addressTy tc s rt dest = some ty) ∨
    (take = false ∧ t = s)
  same : u.root? dest.root = t.root? dest.root

/-- The access record types a take in the store before the clear.
For a copy use the exact path and tags checked at the call. The
descriptor for the slot test is the one before the first operand. -/
private theorem UpdateRead.positions {tc : TypeCells Ty} {rt : Root → Option Ty}
    {s t u : Store} {dest : Place} {ty : Ty} {old : Owned} {take : Bool}
    (h : UpdateRead tc rt s t u dest ty old take)
    (copy : u.root? dest.root = s.root? dest.root → u.get? dest = some (.owned old) →
      typedAt tc u rt ty dest = true)
    (slot : slotFilled tc s rt dest = true) (nf : dest.root.isFrozen = false) :
    pendingPosition tc t rt ty dest = true ∧ pendingPosition tc u rt ty dest = true := by
  have position := (CallFill.position_root (tc := tc) (rt := rt) (t := ty) h.same).2
  suffices ready : pendingPosition tc t rt ty dest = true from ⟨ready, position.trans ready⟩
  rcases h.first with ⟨_, put, addr⟩ | ⟨_, rfl⟩
  · have change : RowKept.Edit s t dest := .inr ⟨none, put⟩
    have typed := change.typed (RowKept.protect (fun _ => Nat.le_refl _))
      (EntriesTyped.typed_of_address addr ⟨_, h.read⟩)
    exact Bool.and_eq_true_iff.mpr ⟨typed, Bool.and_eq_true_iff.mpr ⟨(CallFill.slot_eq change).trans slot,
      Bool.and_eq_true_iff.mpr ⟨(change.last (RowKept.protect (fun _ => Nat.le_refl _))).trans
        (CallFill.last_of_get h.read), by rw [nf]; rfl⟩⟩⟩
  · have typed := copy h.same ((StateProof.get?_of_same_root dest h.same).trans h.read)
    rw [CallFill.typed_root h.same] at typed
    exact Bool.and_eq_true_iff.mpr ⟨typed, Bool.and_eq_true_iff.mpr ⟨slot, Bool.and_eq_true_iff.mpr
      ⟨CallFill.last_of_get h.read, by rw [nf]; rfl⟩⟩⟩

private theorem CheckedCall.updateRead {p : RPlace Ty} {actuals : List (Arg Ty)}
    {dest : Place} {old : Owned} {ty : Ty} {G : TargetMap}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args actuals 1)
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (held : heldWellFormed before d.f.act = true)
    (ready : FirstEvent.Ready d.context (stateBeforeLast d.context d.input d.node.evs) p)
    (type : d.b.placeTy d.R.tc p = some ty)
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true) :
    ∃ t, d.snapshot (argumentStart d.widths d.context (d.captures d.node.evs.dropLast)
      (.update p fa actuals ws)) = some t ∧
      UpdateRead d.R.tc (d.R.rootTy d.st.frames before) before t d.store dest ty old
        (targetConsumed d.context p) := by
  obtain ⟨l, hl, sel, mem, chosen⟩ := CallAccess.selectedTarget (d := d.toRowContext)
    (split_last last) cut good shared ready pending
    (d.pendingUnfrozen (by rw [pending]; exact List.mem_singleton_self _)) selected matched
  obtain ⟨_, t, _, _, atT, first⟩ := CallAccess.target (r := d.toRowRun)
    (split_last last) cut pending selected matched
  have same := h.updateRoot (d := d) last atT hl chosen mem held
  refine ⟨t, atT, ?_⟩
  rcases first with ⟨take, get, put, a, declared, addr⟩ | ⟨copy, eq, get⟩
  · have eq := Option.some.inj (declared.symm.trans type)
    subst a
    exact ⟨get, .inl ⟨take, put, addr⟩, same⟩
  · have read := (StateProof.get?_of_same_root dest same).symm.trans get
    exact ⟨eq ▸ read, .inr ⟨copy, eq⟩, same⟩

omit [Code C P] in
/-- Only the path to the copied value needs to survive the other
argument moves. At a range, use its saved elements in order. -/
private theorem CopyAt.of_qualified {tc : TypeCells Ty} {rt : Root → Option Ty}
    {dest : Place} {old : Owned} {ty : Ty} {x : Sel}
    (typed : RowEdit.selectionTyped tc before rt ty x = true)
    (same : now.root? dest.root = before.root? dest.root)
    (read : now.get? dest = some (.owned old)) : CopyAt tc now rt dest ty x := by
  have one {q : Place} {a : Ty} (addr : RowEdit.addressTy tc before rt q = some a)
      (under : q.covers dest = true) : typedAt tc now rt a q = true := by
    have keep : now.root? q.root = before.root? q.root := by
      rw [← (ov_covers_iff.mp under).1]
      exact same
    have addr' := (CallFill.position_root (tc := tc) (rt := rt) (t := a) (d := q) keep).1.trans addr
    obtain ⟨v, get, _⟩ := copiedParent (q := q) (path := []) read
      (by simpa [Place.below] using under)
    exact EntriesTyped.typed_of_address addr' ⟨_, get⟩
  cases x with
  | one q => exact one (beq_iff_eq.mp typed)
  | elems base es =>
    obtain ⟨_, a, _, _, he, _, elems⟩ := RowEdit.range_types typed
    intro q mem under u el
    obtain rfl := Option.some.inj ((rangeElem_eq he).symm.trans el)
    exact one (elems q mem) under

omit [Code C P] in
private theorem CopyAt.of_entry {tc : TypeCells Ty} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {name : String} {t : Ty} {sel : Sel} {dest : Place}
    (entries : entriesTyped tc store rt b act = true)
    (param : (name, t, BindMode.ref) ∈ b.params) (hit : b.inRow name = true)
    (written : b.writesParam name = true) (root : rootSel store act (.refParam name) = some sel) :
    CopyAt tc store rt dest t sel ∧ ∀ b es, sel = .elems b es → (tc.elem t).isSome = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp param
  have ok := List.all_eq_true.mp entries i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1)
  simp only [hi, hit, argTyped, written, Bool.not_true, Bool.false_or, Bool.false_and, Bool.or_false] at ok
  have typed := ok
  cases get : store.root? (.binding act (entryName name)) with
  | none => simp [rootSel, get] at root
  | some v =>
    cases v with
    | owned => simp [rootSel, get] at root
    | ref q =>
      simp [rootSel, get] at root
      subst sel
      exact ⟨fun _ => by simpa only [bindingTyped, get] using typed, fun _ _ eq => nomatch eq⟩
    | range base es =>
      simp [rootSel, get] at root
      subst sel
      constructor
      · intro q mem _ e el
        simp only [bindingTyped, get, el] at typed
        exact List.all_eq_true.mp typed q mem
      · intro _ _ _
        simp only [bindingTyped, get] at typed
        split at typed
        · rename_i el
          simp [el]
        · cases typed

/-- A resolved parameter used as an update target has an entry in
the enclosing row. Consequently its saved binding is among those
whose types the row agreement checks. -/
private theorem RowDone.copyEntry (row : RowEventsAgreeShared)
    {name : String} {steps : List (StepR Ty)} {actuals : List (Arg Ty)}
    {t : Ty} {sel : Sel} {dest : Place}
    (last : d.node.evs.getLast? = some (.update ⟨.refParam name, steps⟩ fa actuals ws))
    (point : ArgumentPoint d.context (d.R.val d.m d.f) d.store d.f.act
      ⟨.refParam name, []⟩ t sel) :
    CopyAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest t sel ∧
      ∀ b es, sel = .elems b es → (d.R.tc.elem t).isSome = true := by
  obtain ⟨_, formed, _, _, _, cover, _, _, names, _⟩ := d.reached.1
  unfold rowsCover at cover
  have all := atLastEvent (R := d.R) (Bool.and_eq_true_iff.mp cover).2 d.body d.atNode d.state last
  have under : underRow d.R.tc d.context.proves d.b.row true
      (.path ⟨.refParam name, steps⟩) = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 _ List.mem_cons_self
  obtain ⟨entry, mem, checked⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp under).2
  obtain ⟨eq, cat⟩ : entry.path.param = name ∧ entry.cat = .writes := by
    simp only [entryCovers, Bool.and_eq_true, beq_iff_eq, Bool.not_true, Bool.false_or] at checked
    exact ⟨checked.1.1.1, checked.1.1.2⟩
  subst name
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
  have body := List.mem_of_getElem? d.body
  have param := List.all_eq_true.mp (List.all_eq_true.mp rows d.b body) entry mem
  obtain ⟨⟨x, u, m⟩, hm, same⟩ := List.any_eq_true.mp param
  simp only [Bool.and_eq_true, beq_iff_eq] at same
  obtain ⟨rfl, rfl⟩ := same
  have decl := param_decl (boundNames_nodup names body) hm
  have ty : u = t := by
    have ht : d.b.placeTy d.R.tc ⟨.refParam entry.path.param, []⟩ = some t := point.type
    simpa [Body.placeTy, decl, stepsTy] using ht
  subst t
  have ag := row C P Ty d.R d.m d.strand d.st d.f d.fn d.j d.b d.node d.input d.output
    d.store d.events d.ctl d.reached d.running d.point d.body d.atNode
    d.state d.out d.agrees d.shared d.history d.ran
  simp only [frameAgrees, refsTyped, Bool.and_eq_true] at ag
  exact CopyAt.of_entry ag.1.2.1.2.1 hm (List.any_eq_true.mpr ⟨entry, mem, by simp⟩)
    (List.any_eq_true.mpr ⟨entry, mem, by simp [cat]⟩) point.selection

/-- A direct target at a local starts at an owned binding. For the
empty path this follows from the check on whole value writes. For a
projection the check on reference variables excludes a missing deref. -/
private theorem RowDone.copyLocal {name : String} {steps : List (StepR Ty)}
    {actuals : List (Arg Ty)} {t : Ty} {sel : Sel} {dest : Place}
    (last : d.node.evs.getLast? = some (.update ⟨.binding name, steps⟩ fa actuals ws))
    (nd : .deref ∉ steps)
    (point : ArgumentPoint d.context (d.R.val d.m d.f) d.store d.f.act
      ⟨.binding name, []⟩ t sel) :
    CopyAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest t sel := by
  have eq : Sel.one (Place.binding d.f.act name) = sel := Option.some.inj point.selection
  subst sel
  have ty : d.b.placeTy d.R.tc ⟨.binding name, []⟩ = some t := point.type
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  simp only [nodeFormed, Bool.and_eq_true, List.all_eq_true] at formed
  have declared : d.b.decl? name = some (t, .own) := by
    cases hd : d.b.decl? name with
    | none => simp [Body.placeTy, hd] at ty
    | some decl =>
      obtain ⟨u, mode⟩ := decl
      have same : u = t := by simpa [Body.placeTy, hd, stepsTy] using ty
      subst u
      cases mode with
      | own => rfl
      | ref =>
        cases steps with
        | nil =>
          have own : d.b.isOwn name = true :=
            formed.1.1.1.2 _ (Ev.mem_of_getLast? last) name List.mem_cons_self
          simp [Body.isOwn, hd] at own
        | cons first rest =>
          have proj : (Ev.update ⟨.binding name, first :: rest⟩ fa actuals ws).projectionsFormed d.b = true :=
            formed.1.1.1.1.1.2 _ (Ev.mem_of_getLast? last)
          have ne : first ≠ .deref := fun eq => nd (by rw [eq]; exact List.mem_cons_self)
          simp [Ev.projectionsFormed, Ev.places, Body.isRef, hd, ne] at proj
  obtain ⟨_, frames⟩ := d.running.2.2.2.2.2
  have rt : d.R.rootTy d.st.frames d.store (.binding d.f.act name) = some t := by
    simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, declared]
  intro _
  simp [typedAt, typeUnder, Place.binding, Place.covers, rt]

/-- A copied first operand is a read. The old value at its saved
position and the checked layout and tags type that position even if
the update itself invalidates the holder it read through. -/
private theorem RowDone.copyType {p : RPlace Ty} {actuals : List (Arg Ty)}
    {dest : Place} {old : Owned} {ty : Ty} {G : TargetMap}
    (row : RowEventsAgreeShared)
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals ws)).2 = [])
    (type : d.b.placeTy d.R.tc p = some ty)
    (layout : argumentLayoutTyped d.R.tc d.b p = true)
    (tags : variantsProved (fun r => r.holds d.R.tc (d.R.val d.m d.f) d.store d.f.act) p = true)
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true)
    (same : d.store.root? dest.root = before.root? dest.root)
    (read : d.store.get? dest = some (.owned old)) :
    typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) ty dest = true := by
  have access : accessRejection d.context (stateBeforeLast d.context d.input d.node.evs) p = none := by
    cases reject : accessRejection d.context (stateBeforeLast d.context d.input d.node.evs) p with
    | none => rfl
    | some why => simp [evStep, reject] at ok
  have noPart : namesPart p = false := by
    cases bad : namesPart p with
    | false => rfl
    | true => simp [accessRejection, placeRejection, bad] at access
  -- the judgment refuses a target that crosses a measure [TYPE-2]
  have unread : ∀ l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p, l.throughMeasure = false := by
    have clean : writesMeasure d.R.prog (stateBeforeLast d.context d.input d.node.evs)
        (.update p fa actuals ws) = false :=
      measuresUnwritten_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state)
        (split_last last)
    simp only [writesMeasure, Bool.or_eq_false_iff] at clean
    exact fun l mem => Bool.eq_false_iff.mpr fun through => List.any_eq_false.mp clean.1 l mem through
  have kept : p.steps.any StepR.isMeasure = false := by
    obtain ⟨l, mem, _⟩ := CallAccess.selectedTarget (d := d.toRowContext)
      (split_last last) cut good shared (FirstEvent.access access) pending
      (d.pendingUnfrozen (by rw [pending]; exact List.mem_singleton_self _)) selected matched
    exact noMeasure_of_resolved mem (by rw [unread l mem]; rfl)
  have nd : .deref ∉ (writtenSteps d.context p).2 := by
    obtain ⟨_, _, checked, _⟩ := CallAccess.target (r := d.toRowRun)
      (split_last last) cut pending selected matched
    exact RowBinding.fresh_suffix checked
  -- the steps the target access formed in the store before the event, which
  -- give the destination's address there and so at the call
  obtain ⟨z, _, formed, inside, _⟩ := CallAccess.target (r := d.toRowRun)
    (split_last last) cut pending selected matched
  have nf := d.pendingUnfrozen (by rw [pending]; exact List.mem_singleton_self dest)
  obtain ⟨zout, formed⟩ := RowBinding.boundary_fresh (d := d.toRowContext) cut
    (fun _ => d.typesAfter_of) (RowBinding.held_sel shared (RowBinding.boundary_ranges cut) (FirstEvent.access access).1)
    (fun n _ => ((d.comparisonAt cut).2 n).symm) formed inside nf
  have noParts : ∀ t w, StepR.part t w ∉ p.steps := by
    intro t w mem
    have bad : namesPart p = true := List.any_eq_true.mpr ⟨_, mem, rfl⟩
    rw [noPart] at bad
    cases bad
  have noWord : ∀ i, StepR.measure i ∉ p.steps :=
    fun _ mem => List.any_eq_false.mp kept _ mem rfl
  have address (q : Place) (root : dest.root = q.root) :
      RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) q =
        RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q := by
    rw [RowDone.callTypesKept (d := d) last rfl cut]
    exact (CallFill.position_root (tc := d.R.tc) (t := ty) (d := q) (by rw [← root]; exact same)).1
  cases ref : holderOf d.context p with
  | none =>
    have plain : .deref ∉ p.steps := by simpa [writtenSteps, ref] using nd
    have base : ∀ t sel, ArgumentPoint d.context (d.R.val d.m d.f) d.store d.f.act (p.take 0) t sel →
        CopyAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest t sel ∧
          ∀ b es, sel = .elems b es → (d.R.tc.elem t).isSome = true := by
      clear formed inside
      intro t sel point
      obtain ⟨root, steps⟩ := p
      cases root with
      | binding x =>
        have eq : Sel.one (Place.binding d.f.act x) = sel := Option.some.inj point.selection
        exact ⟨RowDone.copyLocal (d := d) last plain point,
          fun _ _ range => nomatch eq.trans range⟩
      | refParam x => exact RowDone.copyEntry (d := d) row last point
      | state x => simp [Body.placeTy] at type
      | constant x =>
        have eq : Sel.one ⟨.constant x, []⟩ = sel := Option.some.inj point.selection
        subst sel
        exact ⟨fun _ => rfl, fun _ _ range => nomatch range⟩
    have there : (∀ k, dest.root ≠ .constant k) → ∃ e,
        RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest = some e := by
      intro named
      obtain ⟨u, sel, point⟩ := ArgumentPoint.atPrefix (c := d.context) (p := p) (t := ty)
        (target := .one dest) ⟨type, concretize_of_resolvePlace selected⟩ 0
      obtain ⟨copy, elems⟩ := base u sel point
      have chosen : rootSel d.store d.f.act p.root = some sel := point.selection
      have start : rootSel (formationStore d.m.store before d.f.act p.root) d.f.act p.root = some sel := by
        rw [← chosen]
        cases root : p.root with
        | refParam x =>
          rw [(rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).2.1 x]
          simp [formationStore, rootSel, Store.root?_setRoot_self]
        | binding | constant => rfl
        | state x => simp [Body.placeTy, root] at type
      unfold RowEdit.fresh at formed
      rw [RowBinding.direct_resolution plain, start] at formed
      rw [address dest rfl]
      refine FormedFit.addressed nf p.steps sel formed noParts noWord ?_ dest inside (ov_covers_refl _)
      intro q mem under
      have root : dest.root = q.root := (ov_covers_iff.mp under).1
      have typed : ∃ a, typedAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) a q = true := by
        cases sel with
        | one q' =>
          obtain rfl := List.mem_singleton.mp mem
          exact ⟨_, copy under⟩
        | elems b es =>
          obtain ⟨e, el⟩ := Option.isSome_iff_exists.mp (elems b es rfl)
          exact ⟨e, copy q mem under e el⟩
      obtain ⟨a, typed⟩ := typed
      exact ⟨a, (address q root).symm.trans
        (CallFill.address_of_typed (fun k eq => named k (root.trans eq))
          (RowEdit.typedAt_some (fun k eq => named k (root.trans eq)) (by rw [← root]; exact nf) typed) typed)⟩
    exact copiedPosition (c := d.context) read nf there type layout tags kept noPart selected 0
      (Nat.zero_le _) (fun t sel point => (base t sel point).1)
      (fun _ _ _ hs eq => plain (eq ▸ List.mem_of_getElem? hs))
  | some name =>
    obtain ⟨g, found, valid⟩ := (FirstEvent.access access).1 name ref
    have named : g.name = name := by simpa using List.find?_some found
    subst name
    obtain ⟨xs, rfl, isRef⟩ := RowBinding.holder_shape ref
    have plain : .deref ∉ xs := by simpa [writtenSteps, ref] using nd
    have actRef : d.b.isRef g.name = true := isRef
    have path : xs.foldl (fun (acc : Option Sel) s => acc.bind fun sel =>
        selStep d.R.tc (d.R.val d.m d.f) d.store sel s)
        ((d.store.root? (.binding d.f.act g.name)).bind Held.sel?) = some (.one dest) := by
      simpa [resolvePlace, resolvePlaceWith, actRef] using selected
    obtain ⟨x, held⟩ := fold_prefix (selStep d.R.tc (d.R.val d.m d.f) d.store) xs _ path 0
    change (d.store.root? (.binding d.f.act g.name)).bind Held.sel? = some x at held
    have callee : (Ev.update (Ty := Ty) ⟨.binding g.name, .deref :: xs⟩ fa actuals ws).callee =
        some (fa, ws) := rfl
    have beforeHeld := RowDone.holderBefore (d := d) last callee cut held
    have walk : xs.foldl (fun o a => o.bind fun y => RowEdit.freshStep d.context.tc (d.R.val d.m d.f)
        before (d.R.rootTy d.st.frames before) y a) (some x) = some z := by
      rcases RowBinding.bound_lookup (d := d.toRowContext) cut beforeHeld with missing | captured
      · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, missing, beforeHeld] using formed
      · simpa [RowEdit.fresh, resolvePlaceWith, formationStore, isRef, captured] using formed
    -- the target is of no frozen value, so its holder is at none
    have start := (RowEdit.freshFold_closed (rt := d.R.rootTy d.st.frames before) (fun _ _ => rfl) xs
      (RowComparison.stored_sibs (RowBinding.boundary_ranges cut) beforeHeld) zout walk).1
    -- the row covers the target for a write, so its holder is at no descriptor word
    have plainRef : g.targets.any (Loc.mayWord d.b) = false := by
      obtain ⟨_, _, _, _, _, cover, _⟩ := d.reached.1
      unfold rowsCover at cover
      have all := atLastEvent (R := d.R) (Bool.and_eq_true_iff.mp cover).2 d.body d.atNode d.state last
      refine Bool.eq_false_iff.mpr fun mark => ?_
      obtain ⟨l, hl, mark⟩ := List.any_eq_true.mp mark
      have loc : l.extend xs ∈ resolve (stateBeforeLast d.context d.input d.node.evs)
          ⟨.binding g.name, .deref :: xs⟩ := by
        simp only [resolve, found]
        exact List.mem_map_of_mem hl
      have under := List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 _ loc
      have plain := plain_of_under under (unread _ loc)
      rw [mayWord_extend, mark] at plain
      cases plain
    obtain ⟨a, decl, typed⟩ : ∃ a, d.b.decl? g.name = some (a, .ref) ∧
        RowEdit.selectionTyped d.R.tc before (d.R.rootTy d.st.frames before) a x = true := by
      obtain ⟨v, root, pick⟩ := Option.bind_eq_some_iff.mp beforeHeld
      have targets : v.targets = some x.places := by
        cases v <;> simp [Held.sel?] at pick <;> subst x <;> rfl
      have hit := List.all_eq_true.mp shared g (List.mem_of_find?_eq_some found)
      simp only [valid, Option.isSome_none, Bool.false_or, root, targets, Bool.or_eq_true, Bool.and_eq_true] at hit
      have side : v.intoFrozen = x.inFrozen := by
        cases v <;> simp [Held.sel?] at pick <;> subst x <;> rfl
      have hit := hit.resolve_left (by rw [side, start]; exact fun h => Bool.noConfusion h.1)
      obtain ⟨u, y, decl, sel, typed⟩ := qualified_strict hit.1 plainRef
      have same : y = x := Option.some.inj (sel.symm.trans pick)
      exact ⟨u, decl, same ▸ typed⟩
    have there : ∃ e,
        RowEdit.addressTy d.R.tc d.store (d.R.rootTy d.st.frames d.store) dest = some e := by
      obtain ⟨e, _, each⟩ := RowFormedStep.typed_places typed
      rw [address dest rfl]
      exact FormedFit.addressed nf xs x walk (fun t w m => noParts t w (List.mem_cons_of_mem _ m))
        (fun i m => noWord i (List.mem_cons_of_mem _ m)) (fun q mem _ => ⟨e, each q mem⟩)
        dest inside (ov_covers_refl _)
    refine copiedPosition (c := d.context) read nf (fun _ => there) type layout tags kept noPart selected 1
      (by simp) ?_ ?_
    · intro t sel point
      have same' : a = t := by
        have ht : d.b.placeTy d.R.tc ⟨.binding g.name, [.deref]⟩ = some t := point.type
        simpa [Body.placeTy, decl, stepsTy, stepTy] using ht
      subst a
      have picked : x = sel := by
        obtain ⟨v, hv, pick⟩ := Option.bind_eq_some_iff.mp held
        have atRef : concretize d.R.tc (d.R.val d.m d.f) d.store d.f.act
            ⟨.binding g.name, [.deref]⟩ = some sel := point.selection
        cases v with
        | owned => cases pick
        | ref _ | range _ _ =>
          simp only [concretize, rootSel, List.foldl_cons, Option.bind_some, List.foldl_nil,
            selStep, Place.binding, Store.get?_root, hv] at atRef
          exact Option.some.inj (pick.symm.trans atRef)
      subst sel
      rw [RowDone.callTypesKept (d := d) last rfl cut]
      exact CopyAt.of_qualified typed same read
    · intro n s lo step eq
      subst s
      cases n with
      | zero => omega
      | succ i => exact plain (List.mem_of_getElem? (show xs[i]? = some .deref from step))

/-- A binding present at an event boundary still has its activation.
The prefix can contain claims as well as reads, writes and moves. -/
theorem RowPrefix.boundAt {reach : StrandReach} {start next : Row P} {s u : Store}
    (path : RowPrefix reach start s next u prior) (roots : FrameStep.Bound s) :
    FrameStep.Bound u := by
  induction path with
  | entry => exact roots
  | step _ advance ih =>
    cases advance with
    | read => exact ih
    | consume _ _ _ put => exact FrameStep.put_bound put ih (.inl rfl)
    | write _ hd put => exact FrameStep.put_bound put ih (.inr (FrameStep.defined_root hd))
    | @claim _ _ _ _ _ _ value _ _ hd _ _ put =>
      cases value with
      | none => cases Option.some.inj put; exact ih
      | some => exact FrameStep.put_bound put ih (.inr (FrameStep.defined_root hd))

/-- Restore a whole origin even when the saved place is a field or a
slot under it. The inverse of the take restores lookups, including at
the whole binding. Other roots need no reordering argument. -/
private theorem UpdateRead.bindingFit {tc : TypeCells Ty} {rt : Root → Option Ty}
    {s t u : Store} {dest : Place} {ty a : Ty} {old : Owned} {take : Bool}
    {act : ActId} {name : String}
    (h : UpdateRead tc rt s t u dest ty old take)
    (pos : pendingPosition tc t rt ty dest = true)
    (fit : fitsTy tc ty old = true)
    (decl : rt (.binding act name) = some a)
    (after : holdsFitExcept tc t a (Place.binding act name) [dest] = true) :
    holdsFitExcept tc s a (Place.binding act name) [] = true := by
  by_cases same : dest.root = .binding act name
  · rcases h.first with ⟨_, clear, _⟩ | ⟨_, rfl⟩
    · obtain ⟨v, put, _, reads⟩ := CallReplay.restoreTake h.read clear
      have full := CallFill.binding (u := v) (.inr ⟨_, put⟩) (fun c h => nomatch same.symm.trans h) pos
        ((reads dest).trans h.read) fit decl after
      simpa only [holdsFitExcept, reads] using full
    · exact CallFill.binding (.inl rfl) (fun c h => nomatch same.symm.trans h) pos h.read fit decl after
  have eq : t.root? (.binding act name) = s.root? (.binding act name) := by
    rcases h.first with ⟨_, clear, _⟩ | ⟨_, rfl⟩
    · obtain ⟨_, set, _⟩ := FrameStep.put_root clear
      rw [set, Store.root?_setRoot_other _ _ (Ne.symm same)]
    · rfl
  have unchanged := StateProof.get?_of_same_root (Place.binding act name) eq
  rw [holdsFitExcept, unchanged] at after
  simpa [holdsFitExcept, exemptUnder, Place.covers, Place.binding, same, Ne.symm same] using after

/-- The ordinary call saves its result bindings. The update
takes or reads its first argument before evaluating its written list.
Only the position and the old value are needed to restore fit. -/
inductive FirstOperand (d : RowDone C P Ty) (before : Store) : Ev Ty → Prop where
  | call {fn : Nat} {xs : List (Arg Ty)} {writes : List (RPlace Ty)} {name : List String}
      (pending : d.ctl.pendingDest = name.map (Place.binding d.f.act)) :
      FirstOperand d before (.call fn xs writes name false)
  | update {p : RPlace Ty} {fn : Nat} {xs : List (Arg Ty)} {writes : List (RPlace Ty)}
      {now : Store} {dest : Place} {ty : Ty} {old : Owned}
      (pending : d.ctl.pendingDest = [dest])
      (snapshot : d.snapshot (argumentStart d.widths d.context (d.captures d.node.evs.dropLast)
        (.update p fn xs writes)) = some now)
      (read : UpdateRead d.R.tc (d.R.rootTy d.st.frames before) before now d.store dest ty old
        (targetConsumed d.context p))
      (pos : pendingPosition d.R.tc now (d.R.rootTy d.st.frames before) ty dest = true)
      (fit : fitsTy d.R.tc ty old = true) :
      FirstOperand d before (.update p fn xs writes)

/-- Named constants keep their initial contents up to the actual
boundary, even if the node has already written other roots. -/
theorem RowDone.constantsBefore {pre : List (Ev Ty)} (cut : d.boundary pre before prior)
    {b : Body Ty} (member : b ∈ d.R.prog) : constantsHeld d.R.tc [b] before = true := by
  have hc := constantsHeld_reached d.reached.2.2.2.1 d.reached.2.2.1
  have body := List.all_eq_true.mp hc b member
  obtain ⟨row, _, rest⟩ := cut.2.2
  have suffix := ConstantsKept.execRow_consts d.st.reach row rest
  have whole := ConstantsKept.execRow_consts d.st.reach d.start d.result
  simp only [constantsHeld, List.all_cons, List.all_nil, Bool.and_true]
  apply List.all_eq_true.mpr
  rintro ⟨x, t⟩ hx
  have eq : before.get? ⟨.constant x, []⟩ = d.m.store.get? ⟨.constant x, []⟩ :=
    (suffix x).symm.trans (whole x)
  simpa only [eq] using List.all_eq_true.mp body (x, t) hx

/-- A held reference can have come from another function. In that
case the declaration used by the physical route can be in any body
of the program. -/
theorem RowDone.constantTarget {pre : List (Ev Ty)} {q : Place} {u : Ty}
    (cut : d.boundary pre before prior) (law : LawfulCells d.R.tc)
    (constant : q.root.isConstant = true)
    (addr : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some u)
    (ready : SlotsReady d.R.tc before (d.R.rootTy d.st.frames before) q) :
    TargetAt d.R.tc before (d.R.rootTy d.st.frames before) u q ∧
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) q = true := by
  obtain ⟨name, hr⟩ : ∃ name, q.root = .constant name := by
    cases eq : q.root <;> simp [Root.isConstant, eq] at constant ⊢
  obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp addr
  have rt : d.R.rootTy d.st.frames before (.constant name) = some a := by
    rw [← hr]
    exact ha
  have find (prog : OwnProgram Ty)
      (found : (prog.findSome? fun b => (b.consts.find? (·.1 == name)).map Prod.snd) = some a) :
      ∃ b ∈ prog, (name, a) ∈ b.consts := by
    induction prog with
    | nil => cases found
    | cons b bs ih =>
      rw [List.findSome?_cons] at found
      cases h : b.consts.find? (·.1 == name) with
      | none =>
        rw [h] at found
        obtain ⟨body, member, decl⟩ := ih found
        exact ⟨body, List.mem_cons_of_mem _ member, decl⟩
      | some pair =>
        obtain ⟨x, t⟩ := pair
        have same : x = name := by simpa using List.find?_some h
        have ty : t = a := by rw [h] at found; exact Option.some.inj found
        subst x t
        exact ⟨b, List.mem_cons_self, List.mem_of_find?_eq_some h⟩
  obtain ⟨b, member, decl⟩ := find d.R.prog rt
  have fits := List.all_eq_true.mp (List.all_eq_true.mp
    (RowDone.constantsBefore (d := d) cut member) b List.mem_cons_self) (name, a) decl
  let base : Place := ⟨.constant name, []⟩
  have full : TargetAt d.R.tc before (d.R.rootTy d.st.frames before) a base := by
    refine ⟨rfl, ?_, rfl⟩
    simp only [holdsFitExcept, exemptUnder, List.filterMap_nil,
      show ([] : List Path).contains [] = false from rfl, Bool.false_or]
    exact fits
  have whole : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) base = some a := by
    simp [RowEdit.addressTy, base, rt, RowEdit.route]
  have cover : base.covers q = true := ov_covers_iff.mpr ⟨hr, q.path, rfl⟩
  obtain ⟨target, slot⟩ := full.follow law whole cover addr ready
  refine ⟨target, ?_⟩
  by_cases same : base = q
  · rw [← same]; rfl
  · exact slot same

/-- The first argument's actual read gives existence, including the
parents of the selected slot. For constants the original storage still
fits. Any other root can need evidence about earlier changes. -/
private theorem RowDone.inheritedSlot {dest : Place} {old : Owned}
    (cut : d.boundary d.node.evs.dropLast before prior)
    (read : before.get? dest = some (.owned old))
    (changed : (∀ c, dest.root ≠ .constant c) → ∀ u,
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true) :
    slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
  apply SlotFilled.of_physical
  intro u addr
  cases hr : dest.root with
  | constant _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
    obtain ⟨_, path, _⟩ := cut.2.2
    have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
    have roots (r : Root) (present : (before.root? r).isSome = true) : before.rootExists r = true := by
      cases r with
      | binding act name => exact List.contains_iff_mem.mpr (bound act name present)
      | _ => rfl
    obtain ⟨existsAt, held⟩ := rel_placeExists_of_get roots read
    exact (RowDone.constantTarget (d := d) cut law (by rw [hr]; rfl) addr
      (slotsReady_of_exists existsAt (.inl held))).2
  | _ => exact changed (fun c eq => by rw [hr] at eq; cases eq) u addr

/-- The destination of an update whose target is rooted at a reference
parameter lies under a place a `writes` entry of that parameter selects in
the store the row started from: the row covers the target's resolution
(`rowsCover`), and the entry selections are those of the row's start
(`RowPrefixReferences`). -/
theorem RowDone.updateWrite (d : RowDone C P Ty) {p : RPlace Ty}
    {fa : Nat} {actuals : List (Arg Ty)} {ws : List (RPlace Ty)} {dest : Place}
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (pending : d.ctl.pendingDest = [dest])
    {name : String} (proot : p.root = .refParam name) :
    ∃ e ∈ d.b.row, e.cat = .writes ∧ e.path.param = name ∧
      ∃ z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        z.covers dest = true := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  obtain ⟨l, hl, both⟩ : ∃ l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p,
      (concretizesB d.R.tc (d.R.val d.m d.f) d.store d.f.act l dest &&
        l.stored d.R.tc (d.R.val d.m d.f) d.store d.f.act dest) = true := by
    rcases RowOwners.pending_shape acts.2 (q := dest) (by rw [pending]; exact List.mem_singleton_self _) with
      ⟨e, y, last', result, _⟩ | ⟨p', f, args, ws', last', _, hit⟩
    · obtain rfl := Option.some.inj (last.symm.trans last')
      rcases result with ⟨_, _, _, _, eq, _⟩ | ⟨_, _, eq⟩ | ⟨_, eq⟩ | eq | ⟨_, eq⟩ <;> cases eq
    · cases Option.some.inj (last.symm.trans last')
      exact List.any_eq_true.mp hit
  have stored := (Bool.and_eq_true_iff.mp both).2
  obtain ⟨_, _, _, _, _, cover, _⟩ := d.reached.1
  have all := atLastEvent (R := d.R) (Bool.and_eq_true_iff.mp cover).2 d.body d.atNode d.state last
  have under : underRow d.R.tc d.context.proves d.b.row true l = true :=
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp all).2 l hl
  have one : resolve (stateBeforeLast d.context d.input d.node.evs) p = [.path p] := by
    simp only [resolve, proot]
  rw [one, List.mem_singleton] at hl
  subst hl
  obtain ⟨e, he, hw, hroot, r, hr, covers⟩ := selectedEntry under stored (.inr ⟨name, proot⟩)
  rw [heldRowPlaces_same e.path ((d.comparisonAt d.finalBoundary).2 _)] at hr
  refine ⟨e, he, hw, ?_, r, hr, covers⟩
  have eq : p.root = .refParam e.path.param := hroot
  rw [proot] at eq
  cases eq
  rfl

/-- An update's destination outside the activation lies under a place a
`writes` entry of the running frame's row selects in the store the row
started from, or in the state of the object the statement open there holds.
A call saves no destination in another object's state but one the frame names
(`callState`), and no statement binding of a running frame selects such a
state (`binder_unnamed`). -/
theorem RowDone.updateSource (d : RowDone C P Ty) {p : RPlace Ty} {fa : Nat}
    {actuals : List (Arg Ty)} {ws : List (RPlace Ty)} {dest : Place}
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (pending : d.ctl.pendingDest = [dest]) (away : outsideAct d.f.act dest = true) :
    (∃ e ∈ d.b.row, e.cat = .writes ∧
      ∃ z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        z.covers dest = true) ∨
      d.b.openState d.j d.m.store d.f.act = some ⟨dest.root, []⟩ := by
  cases RowEdits.dest_origin d (q := dest) (by rw [pending]; exact List.mem_singleton_self _) with
  | entry e mem writes z selected cover => exact .inl ⟨e, mem, writes, z, selected, cover⟩
  | own y root => simp [outsideAct, root] at away
  | statement y binder o root bound =>
    have acts := d.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    have origin : d.b.openState d.j d.m.store d.f.act = some ⟨.state o, []⟩ ∨
        StateHeld.Names d.m.trace d.f o := by
      rcases RowEdits.update_call acts.2 pending last with ⟨entry, args, resume, ctl⟩ |
          ⟨name, args, waits, writes, next, ctl⟩
      · exact d.callState ctl (.inr ⟨dest, List.mem_singleton_self _, root⟩)
      · exact d.hostState ctl List.mem_cons_self root
    rcases origin with opened | named
    · right
      rw [root]
      exact opened
    · obtain ⟨ks, bound⟩ := bound
      exact (OpenBelow.binder_unnamed d.reached d.running d.point d.body binder
        ⟨_, _, bound, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ named).elim

/-- A place under no binding of an activation lies outside it. -/
private theorem outside_of_root {act : ActId} {q : Place} (h : ∀ y, q.root ≠ .binding act y) :
    outsideAct act q = true := by
  unfold outsideAct
  split
  · rename_i a y hr
    exact bne_iff_ne.mpr fun eq => h y (by rw [hr, eq])
  · rfl

/-- An update's destination is not rooted at a named constant: the row
cover refuses a location that starts at one, and a place a reference
parameter's `writes` entry selects is not one (`writesNotConstant`)
[CONST-2, SET-1]. -/
theorem RowDone.updateNotConstant (d : RowDone C P Ty) (all : d.R.AllAgree d.m) {dest : Place}
    (pending : d.ctl.pendingDest = [dest]) {c : String} (root : dest.root = .constant c) : False := by
  cases RowEdits.dest_origin d (q := dest) (by rw [pending]; exact List.mem_singleton_self _) with
  | entry e mem writes z selected cover =>
    obtain ⟨_, ended, found, _, mode, callers, frames⟩ := d.running
    have stack := d.reached.stack ended found
    have agree := all.2 ended d.strand d.st found
    rw [Strand.awaited_run mode] at agree
    rw [frames] at agree stack
    obtain ⟨_, suspended⟩ := agree
    exact writesNotConstant callers [] d.f _ suspended stack d.fn d.j d.b d.point d.body z
      (entryWrite mem writes selected) c ((ov_covers_iff.mp cover).1.symm.trans root)
  | own y own => cases root.symm.trans own
  | statement y _ o state _ => cases root.symm.trans state

/-- A reached entry target outside the activation that a written place
covers is in its storage's window at a boundary: the waiting frame that owns
or holds it keeps it there where the row starts (`entrySlot`), and the row keeps it
there up to the boundary (`RowBoundarySelected`'s entry-window clause). -/
private theorem RowDone.entryWindow (d : RowDone C P Ty)
    (all : d.R.AllAgree d.m) (selectedAt : RowBoundarySelected) {pre : List (Ev Ty)} {before : Store}
    {prior : List RowEvent} (cut : d.boundary pre before prior)
    {name : String} {t : Ty} {E z : Place}
    (param : (name, t, BindMode.ref) ∈ d.b.params) (inRow : d.b.inRow name = true)
    (target : E ∈ heldTargets d.m.store (.binding d.f.act (entryName name)))
    (out : outsideAct d.f.act E = true)
    (write : z ∈ writeEntryPlaces d.m.store d.b d.f.act) (cover : z.covers E = true) :
    slotFilled d.R.tc before (d.R.rootTy d.st.frames before) E = true := by
  have start := d.entrySlot all (d.entryValue param inRow target) (fun _ root => d.entryHolds target root)
    write cover
  have hole : E ∈ rowEntryTargets d.m.store d.b d.f.act d.j := by
    unfold rowEntryTargets rowHoles
    apply List.mem_append_left
    apply List.mem_append_right
    refine List.mem_flatMap.mpr ⟨(name, t, .ref), param, ?_⟩
    simp only [inRow, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact target
  exact (selectedAt C P Ty d _ _ _ cut).1 E hole out start

/-- Slot membership of an update destination that a reference
parameter's entry selects: the parameter's place covers it in the row's
written places, so the waiting frame that owns it keeps it in its window
where the row starts, and the row keeps it there up to the boundary. -/
theorem RowDone.entryUpdateSlot (d : RowDone C P Ty)
    (all : d.R.AllAgree d.m) (selectedAt : RowBoundarySelected) {p : RPlace Ty} {fa : Nat} {actuals : List (Arg Ty)}
    {ws : List (RPlace Ty)} {before : Store} {prior : List RowEvent} {dest : Place} {old : Owned}
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (pending : d.ctl.pendingDest = [dest]) :
    ∀ name x, p.root = .refParam name → rootSel before d.f.act (.refParam name) = some x →
      dest ∈ x.places → before.get? dest = some (.owned old) → (∀ c, dest.root ≠ .constant c) → ∀ u,
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
  intro name x proot lookup mem _ _ _ _
  obtain ⟨acc, _, _, same, _⟩ := CallAccess.targetAt (r := d.toRowRun) (split_last last) cut
  have roots := ((rowPrefixReferences C P Ty d (rowPrefixBindings C P Ty d).1).1 acc).1 name
  rw [same, lookup] at roots
  have ag := d.agrees
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at ag
  have passed := ag.1.2.2.1
  have notHere := ov_root_ok passed (.refParam name) dest
    (ov_places_reach (by rw [← roots]; exact mem))
  obtain ⟨e, he, hw, param, z, hz, cover⟩ :=
    d.updateWrite last pending proot
  subst param
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  obtain ⟨t, decl⟩ := rowParameter rows (List.mem_of_getElem? d.body) he
  have inRow : d.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, he, by simp⟩
  have target : dest ∈ heldTargets d.m.store (.binding d.f.act (entryName e.path.param)) := by
    rw [heldTargets_of_rootSel roots.symm]
    exact mem
  exact d.entryWindow all selectedAt cut decl inRow target (outside_of_root notHere) (entryWrite he hw hz) cover

/-- Slot membership of an update destination that a valid holder's
selection reaches at the boundary before the event. Inside the activation,
or strictly under a reached entry target or the state of the open statement,
`RowBoundarySelected` gives it. A whole state is no slot. Otherwise the
destination is a reached entry target itself: the row's written places cover
it, and the waiting frame that owns or holds it keeps it. -/
theorem RowDone.holderUpdateSlot (d : RowDone C P Ty)
    (all : d.R.AllAgree d.m) (selectedAt : RowBoundarySelected) {p : RPlace Ty} {fa : Nat}
    {actuals : List (Arg Ty)}
    {ws : List (RPlace Ty)} {before : Store} {prior : List RowEvent} {dest : Place} {old : Owned}
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (pending : d.ctl.pendingDest = [dest]) :
    ∀ g ∈ (stateBeforeLast d.context d.input d.node.evs).holders,
      g.invalid = none → holderOf d.context p = some g.name → ∀ x,
      (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x →
      dest ∈ x.places → before.get? dest = some (.owned old) → (∀ c, dest.root ≠ .constant c) → ∀ u,
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
  intro g mem valid _ x lookup inSel _ _ _ _
  have mem' : g ∈ (d.captures d.node.evs.dropLast).input.holders := by
    rw [(d.toRowRun.capturePositions _).2.2.1]
    exact mem
  obtain ⟨w, sel, occ, _⟩ := (selectedAt C P Ty d _ _ _ cut).2 g mem' valid
  rw [sel.root, Option.bind_some] at lookup
  have places : w.targets = x.places := by
    have hp := sel.places
    cases hw : w.held with
    | owned _ => simp [hw, Held.sel?] at lookup
    | ref q =>
      simp only [hw, Held.sel?, Option.some.injEq] at lookup
      simp only [hw, Held.targets, Option.some.injEq] at hp
      rw [← hp, ← lookup]
      rfl
    | range b es =>
      simp only [hw, Held.sel?, Option.some.injEq] at lookup
      simp only [hw, Held.targets, Option.some.injEq] at hp
      rw [← hp, ← lookup]
      rfl
  have qw : dest ∈ w.targets := by
    rw [places]
    exact inSel
  cases hout : outsideAct d.f.act dest with
  | false => exact occ dest qw (.inl hout)
  | true =>
    rcases d.updateSource last pending hout with ⟨e, he, hw, z, hz, cover⟩ | opened
    rotate_left
    · by_cases eq : (⟨dest.root, []⟩ : Place) = dest
      · rw [← eq]
        rfl
      · have hole : (⟨dest.root, []⟩ : Place) ∈ rowEntryTargets d.m.store d.b d.f.act d.j :=
          List.mem_append_right _ (by rw [opened]; exact List.mem_singleton_self _)
        exact occ dest qw (.inr ⟨_, hole, ov_covers_iff.mpr ⟨rfl, dest.path, rfl⟩, eq⟩)
    have rows : rowsOnRefParams d.R.prog = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
    obtain ⟨t, decl⟩ := rowParameter rows (List.mem_of_getElem? d.body) he
    have inRow : d.b.inRow e.path.param = true := List.any_eq_true.mpr ⟨e, he, by simp⟩
    cases hr : d.m.store.root? (.binding d.f.act (entryName e.path.param)) with
    | none =>
      rw [hr] at hz
      simp [heldRowPlaces, rowSels_none] at hz
    | some v =>
      rw [hr] at hz
      obtain ⟨E, hE, rfl⟩ := heldRowPlaces_target hz
      have target : E ∈ heldTargets d.m.store (.binding d.f.act (entryName e.path.param)) := by
        simpa [heldTargets, hr] using hE
      have under : E.covers dest = true := ov_covers_trans (ov_covers_below E _) cover
      by_cases eq : E = dest
      · subst eq
        exact d.entryWindow all selectedAt cut decl inRow target hout
          (entryWrite he hw (by rw [hr]; exact hz)) cover
      · have hole : E ∈ rowEntryTargets d.m.store d.b d.f.act d.j := by
          unfold rowEntryTargets rowHoles
          apply List.mem_append_left
          apply List.mem_append_right
          refine List.mem_flatMap.mpr ⟨(e.path.param, t, .ref), decl, ?_⟩
          simp only [inRow, beq_self_eq_true, Bool.and_self, ↓reduceIte]
          exact target
        exact occ dest qw (.inr ⟨E, hole, under, eq⟩)

/-- The access supplies the slot bound for a newly formed target.
For an inherited slot we still need occupancy of the particular entry
or holder at this boundary. The same position then serves both the
origin recovery and the suspended frame. -/
theorem CheckedCall.firstUpdate {p : RPlace Ty} {actuals : List (Arg Ty)}
    {dest : Place} {old : Owned} {ty : Ty} {G : TargetMap}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args actuals 1)
    (row : RowEventsAgreeShared)
    (last : d.node.evs.getLast? = some (.update p fa actuals ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (held : heldWellFormed before d.f.act = true)
    (ok : (evStep d.context (stateBeforeLast d.context d.input d.node.evs)
      (.update p fa actuals ws)).2 = [])
    (type : d.b.placeTy d.R.tc p = some ty)
    (layout : argumentLayoutTyped d.R.tc d.b p = true)
    (tags : variantsProved (fun r => r.holds d.R.tc (d.R.val d.m d.f) d.store d.f.act) p = true)
    (pending : d.ctl.pendingDest = [dest])
    (selected : resolvePlace d.R.tc d.b (d.R.val d.m d.f) d.store d.f.act p = some (.one dest))
    (matched : updateMatches d.context (d.R.val d.m d.f) d.store d.f.act d.input
      (stateBeforeLast d.context d.input d.node.evs) d.node.evs d.events p [dest] old = true)
    (fit : fitsTy d.R.tc ty old = true)
    (entry : ∀ name x, p.root = .refParam name → rootSel before d.f.act (.refParam name) = some x →
      dest ∈ x.places → before.get? dest = some (.owned old) → (∀ c, dest.root ≠ .constant c) → ∀ u,
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true)
    (holder : ∀ g ∈ (stateBeforeLast d.context d.input d.node.evs).holders,
      g.invalid = none → holderOf d.context p = some g.name → ∀ x,
      (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x →
      dest ∈ x.places → before.get? dest = some (.owned old) → (∀ c, dest.root ≠ .constant c) → ∀ u,
      RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) dest = some u →
      slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true) :
    FirstOperand d before (.update p fa actuals ws) ∧
      pendingPosition d.R.tc d.store (d.R.rootTy d.st.frames d.store) ty dest = true ∧
      ∃ mid, d.snapshot (argumentStart d.widths d.context (d.captures d.node.evs.dropLast)
          (.update p fa actuals ws)) = some mid ∧
        UpdateRead d.R.tc (d.R.rootTy d.st.frames before) before mid d.store dest ty old
          (targetConsumed d.context p) ∧
        pendingPosition d.R.tc mid (d.R.rootTy d.st.frames before) ty dest = true ∧
        slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
  obtain ⟨t, snapshot, read⟩ := h.updateRead (d := d) last cut good shared held (updateReady ok)
    type pending selected matched
  have slot : slotFilled d.R.tc before (d.R.rootTy d.st.frames before) dest = true := by
    rcases CallPosition.update (r := d) (split_last last) cut good shared ok pending
        (d.pendingUnfrozen (by rw [pending]; exact List.mem_singleton_self _)) selected matched with
      fresh | ⟨name, x, root, lookup, mem⟩ | ⟨g, live, valid, ref, x, lookup, mem⟩
    · exact fresh
    · exact RowDone.inheritedSlot (d := d) cut read.read (entry name x root lookup mem read.read)
    · exact RowDone.inheritedSlot (d := d) cut read.read (holder g live valid ref x lookup mem read.read)
  have copy := RowDone.copyType (d := d) row last cut good shared ok type layout tags
    pending selected matched
  rw [RowDone.callTypesKept (d := d) last rfl cut] at copy ⊢
  obtain ⟨position, after⟩ := read.positions copy slot
    (d.pendingUnfrozen (by rw [pending]; exact List.mem_singleton_self _))
  exact ⟨.update pending snapshot read position fit, after, t, snapshot, read, position, slot⟩

/-- The last event can invalidate a holder, but the live owner of a
passed reference cannot be among the moved arguments. Recover the
binding before the event, not just its unconsumed parts after it. -/
private theorem CheckedCall.localArgument
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (first : FirstOperand d before e)
    (output : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs) e).1)
    (row : RowEventsAgreeShared) {x : String} {a : Ty} {p : RPlace Ty} {l : Loc Ty}
    (passed : Arg.ref p ∈ callActuals e)
    (loc : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (root : l.root = .binding x) (decl : d.b.decl? x = some (a, .own))
    (live : x ∈ (stateBeforeLast d.context d.input d.node.evs).live) :
    TargetAt d.R.tc before (d.R.rootTy d.st.frames before) a (Place.binding d.f.act x) := by
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  obtain ⟨pairs, empty⟩ := lastCallChecks formed apart last callee
  have survives : x ∈ d.output.live := by
    rw [output]
    exact localArgumentLive formed apart last callee passed loc root live
  have after : holdsFitExcept d.R.tc d.store a (Place.binding d.f.act x) d.ctl.pendingDest = true := by
    have ag := row C P Ty d.R d.m d.strand d.st d.f d.fn d.j d.b d.node d.input d.output
      d.store d.events d.ctl d.reached d.running d.point d.body d.atNode
      d.state d.out d.agrees d.shared d.history d.ran
    simp only [frameAgrees, fitsIn, liveFit, Bool.and_eq_true, List.all_eq_true] at ag
    have fit := ag.1.1.1.1 x survives
    rw [decl] at fit
    exact fit
  have keep (t : Store)
      (snapshot : d.snapshot (argumentStart d.widths d.context (d.captures d.node.evs.dropLast) e) = some t) :
      d.store.get? (Place.binding d.f.act x) = t.get? (Place.binding d.f.act x) := by
    apply StateProof.get?_of_same_root
    apply h.writtenRoot (d := d) last callee snapshot
    intro name moved own eq
    have same : x = name := (Root.binding.inj eq).2
    subst name
    exact notMoved pairs empty passed loc root _ moved own
  have rt : d.R.rootTy d.st.frames before (.binding d.f.act x) = some a := by
    obtain ⟨_, frames⟩ := d.running.2.2.2.2.2
    simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, decl]
  have full : holdsFitExcept d.R.tc before a (Place.binding d.f.act x) [] = true := by
    cases first with
    | @call fn xs writes name pending =>
      have same := keep before (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
      have fit : holdsFitExcept d.R.tc d.store a (Place.binding d.f.act x) [] = true := by
        rw [pending] at after
        by_cases mem : x ∈ name
        · exact callResultArgumentFit d last pending mem decl live passed loc root
        · have none_ : exemptUnder (Place.binding d.f.act x) (name.map (Place.binding d.f.act)) = [] := by
            refine List.filterMap_eq_nil_iff.mpr fun q hq => ?_
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
            have ne : y ≠ x := fun eq => mem (eq ▸ hy)
            simp [Place.covers, Place.binding, ne, Ne.symm ne]
          simp only [holdsFitExcept, none_] at after
          simpa [holdsFitExcept, exemptUnder] using after
      simpa only [holdsFitExcept, same] using fit
    | update pending snapshot read pos fit =>
      apply read.bindingFit pos fit rt
      rw [pending, holdsFitExcept, keep _ snapshot] at after
      exact after
  refine ⟨?_, full, by simp [typedAt, typeUnder, Place.binding, Place.covers, rt]⟩
  obtain ⟨_, path, _⟩ := cut.2.2
  have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
  have active := bound d.f.act x (holds_of_holdsFitExcept_nil full)
  simp [Store.placeExists, Place.binding, Store.rootExists, active]

/-- At a reference argument the earlier part of the event can contain
a marked take. From its snapshot onwards every move is whole. The types may be
those the argument is judged at, which are the declared ones outside every
frozen value, where a take is. -/
private theorem CheckedCall.evaluation
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (i : Nat) (snapshot : d.snapshot (argumentStart d.widths d.context (d.captures d.node.evs.dropLast) e +
      (earlierAccesses d.widths d.context (d.captures d.node.evs.dropLast).input (callActuals e) i).length) = some now)
    {rt : Root → Option Ty} (agree : ∀ r : Root, r.isFrozen = false → rt r = d.R.rootTy d.st.frames now r) :
    let a := d.captures d.node.evs.dropLast
    let n := argumentStart d.widths d.context a e + (earlierAccesses d.widths d.context a.input (callActuals e) i).length
    CallReplay.Evaluation d rt a.accesses n
      (RowEvent.accesses d.events).length before now d.store := by
  obtain ⟨start, limit⟩ := CallAccess.bounds (r := d.toRowRun) (split_last last) callee i
  have init := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  obtain ⟨_, _, _, path, _⟩ := d.finalBoundary
  have noBegin := callBeginsNothing (d := d) last callee
  have first : CallReplay.Interval d _ _ before now :=
    ⟨init, snapshot, Nat.le_trans start (Nat.le_add_right _ _), limit⟩
  refine ⟨first, ⟨snapshot, path.storeBefore, limit, Nat.le_refl _⟩, ?_, ?_⟩
  · intro x lo hi
    have roots : d.R.rootTy d.st.frames x.before = d.R.rootTy d.st.frames now :=
      (spanTypes (d := d) noBegin
        ⟨init, x.path.storeBefore, lo, Nat.le_trans (Nat.le_of_lt hi) limit⟩).trans
        (spanTypes (d := d) noBegin first).symm
    rcases x.unmoved_or_unfrozen with same | nf
    · exact .inl same
    rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee x lo with
      read | ⟨_, _, _, _, _, _, _, _, _, take⟩ | ⟨_, _, _, take⟩
    · exact .inl read
    · exact .inr ⟨take.put, (take.source roots).imp_right fun ⟨w, t, get, addr⟩ =>
        ⟨w, t, get, (RowEdit.address_root (agree _ nf)).trans addr⟩⟩
    · exact .inr ⟨take.put, (take.source roots).imp_right fun ⟨w, t, get, addr⟩ =>
        ⟨w, t, get, (RowEdit.address_root (agree _ nf)).trans addr⟩⟩
  · intro x lo _
    rcases h.writtenMove (d := d) last callee x (Nat.le_trans (Nat.le_add_right _ _) lo) with
      read | ⟨name, _, _, binding, put⟩
    · exact .inl read
    · exact .inr ⟨by rw [binding]; rfl, put⟩

/-- The values of the frozen objects fit what their handles name at each cut of
the row (`RowContext.contents`). -/
private theorem RowDone.contentsAt {n : Nat} {now : Store} (snapshot : d.snapshot n = some now)
    (within : n ≤ (RowEvent.accesses d.events).length) : FrozenFits d.R.tc (d.R.rootTy d.st.frames now) now := by
  rcases Nat.lt_or_eq_of_le within with lt | rfl
  · obtain ⟨a, at_⟩ := d.toRowRun.access_at n lt
    obtain rfl : now = a.before := Option.some.inj (snapshot.symm.trans (at_ ▸ a.path.storeBefore))
    exact d.contents a.path
  · obtain ⟨_, _, _, path, _⟩ := d.finalBoundary
    obtain rfl : now = d.store := Option.some.inj (snapshot.symm.trans path.storeBefore)
    exact d.contents path

/-- What a call tells of a reference argument in the store at the boundary
before its event: the selection the call passes is formed and checked there at
types `rt`, which are the declared ones outside every frozen value, each key
set and handle passed is one the argument records there, and a selection in a
frozen value is placed at the parameter's type, where that value has the type
its object was created at. -/
private structure ArgumentAt (d : RowDone C P Ty) (before : Store) (p : RPlace Ty) (v : Held) (t : Ty)
    (rt : Root → Option Ty) (z : Sel) : Prop where
  agree : ∀ r : Root, r.isFrozen = false → rt r = d.R.rootTy d.st.frames before r
  held : v.sel? = some z
  formed : resolveFormation d.context (d.R.val d.m d.f) before d.f.act [] p = v.sel?
  walk : ArgumentWalk d.context (d.R.val d.m d.f) before d.f.act p v
  lengths : CallReplay.LengthsHeld d.R.tc (d.R.val d.m d.f) before rt d.f.act p
  fresh : RowEdit.fresh d.context (d.R.val d.m d.f) before before rt d.f.act [] p = some z
  keys : ∀ k ∈ v.selectors, k ∈ formedSelectors d.R.tc d.b (d.R.val d.m d.f) before d.f.act p
  starts : ∀ name xs, p = ⟨.binding name, .deref :: xs⟩ →
    before.root? (.binding d.f.act name) = d.store.root? (.binding d.f.act name)
  content : ∀ o T, rt (.frozen o) = some T →
    ∃ w, before.root? (.frozen o) = some (.owned w) ∧ fitsTy d.R.tc T w = true
  placed : z.inFrozen = true → RowEdit.selectionPlaced d.R.tc before rt t z = true

/-- A single comparison store for all arguments, even if a later move
or the callee's write invalidates the holder used by this argument.
Its formation checks are taken at its own snapshot. -/
theorem CheckedCall.argumentBefore
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (cut : d.boundary d.node.evs.dropLast before prior)
    {i : Nat} {name : String} {p : RPlace Ty} {t : Ty} {v : Held}
    (actual : (callActuals e)[i]? = some (.ref p))
    (param : cb.params[i + callOffset e]? = some (name, t, BindMode.ref))
    (typed : TypedArgument d.context t p)
    (arg : SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) p v) :
    ∃ rt z, ArgumentAt d before p v t rt z := by
  obtain ⟨now, z, snapshot, source, placed⟩ := d.toRowWhole.referenceSource last callee body actual param
  have origin := h.origin actual typed arg
  have eval := h.evaluation (d := d) last callee cut i snapshot
    (rt := d.typesIn now (d.captures d.node.evs.dropLast) p) fun _ => d.toRowRun.typesIn_of
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  obtain ⟨held, formed, walk, lengths, fresh, keys, starts⟩ := origin.replay (d := d) cut eval law source arg
  have same : now.frozenRoots = before.frozenRoots :=
    eval.first.forward (fun s => s.frozenRoots = before.frozenRoots) rfl
      fun a _ _ prev => (RowEdit.advance_frozen a.advance).trans prev
  refine ⟨_, z, ⟨fun r nf => ?_, held, formed, walk, lengths, fresh, keys, starts, fun o T top => ?_, fun side => ?_⟩⟩
  · rw [← spanTypes (d := d) (callBeginsNothing (d := d) last callee) eval.first]
    exact d.toRowRun.typesIn_of nf
  · obtain ⟨w, value, fit⟩ := RowDone.contentsAt (d := d) snapshot eval.first.within _ o T top
    exact ⟨w, (RowEdit.frozen_root same o).symm.trans value, fit⟩
  · obtain ⟨o, root⟩ : ∃ o, (RowOperands.anchor z).root = .frozen o := by
      have side : (RowOperands.anchor z).root.isFrozen = true := by cases z <;> exact side
      cases hr : (RowOperands.anchor z).root <;> simp [hr, Root.isFrozen] at side
      exact ⟨_, rfl⟩
    rw [RowOperands.placed_congr (u := now) (by rw [root]; exact (RowEdit.frozen_root same o).symm)]
    exact placed

/-- Both a normal move and a marked take are apart from the final
selection of a reference argument. A range is compared with its base
as well as its elements, including when that list is empty. -/
private theorem CheckedCall.argumentEdits {G : TargetMap} {x : Sel} {p : RPlace Ty}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    (arg : Arg.ref p ∈ callActuals e)
    (placed : SibsO (some x) ∧ (x.inFrozen = false → ∃ l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p,
      RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l x)) :
    CallReplay.During d (d.captures d.node.evs.dropLast).accesses (RowEvent.accesses d.events).length
      (fun a => a.before = a.after ∨
        (RowKept.Edit a.before a.after a.access.place ∧ (Sel.one a.access.place).beside x)) := by
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  have apart := d.reached.comparedArguments d.body d.atNode d.state
  obtain ⟨pairs, empty⟩ := lastCallChecks formed apart last callee
  intro a lo _
  cases side : x.inFrozen with
  | true =>
    by_cases read : a.access.kind = .read
    · exact .inl (a.advance.read_store read).symm
    rcases a.advance.storeEffect with ⟨same, _⟩ | ⟨v, put, _⟩
    · exact .inl same.symm
    · exact .inr ⟨.inr ⟨v, put⟩, RowComparison.beside_frozen (a.unfrozen read) placed.1 side⟩
  | false =>
  obtain ⟨l, loc, right⟩ := placed.2 side
  rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee a lo with
    read | ⟨index, _, _, q, f, xs, writes, eq, mark, take⟩ | ⟨q, member, _, take⟩
  · exact .inl read
  · subst e
    have atNode : nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
      simp [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, d.atNode, RowRun.context, ctxAt]
    have ready := updateReady (accepted_last_event d.reached.1.1 atNode last)
    obtain ⟨r, hr, sel, mem, left⟩ :=
      CallAccess.selectedTake (d := d.toRowContext) (split_last last) cut good shared ready index take
    have consume : (true, q) ∈ (Ev.update q f xs writes).argPlaces d.context := by
      simp [Ev.argPlaces, mark]
    have pass : (false, p) ∈ (Ev.update q f xs writes).argPlaces d.context :=
      List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨.ref p, arg, rfl⟩)
    have sep := moveApart (c := d.context) pairs consume pass r hr l loc
    have clear := (RowComparison.compare facts left right).2.2 (by simp [overlapsLoc]; exact sep)
    refine .inr ⟨.inr ⟨none, take.put⟩, ?_, ?_, ?_⟩
    · intro w hw
      rw [List.mem_singleton.mp hw]
      exact clear.1 _ mem
    · intro w hw
      rw [List.mem_singleton.mp hw]
      exact clear.2.1 _ mem
    · intro _ _ _ hb
      cases hb
  · obtain ⟨t, ty, _⟩ := take.typed
    obtain ⟨name, _, rfl⟩ := h.movedBinding empty member ty
    have left : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G
        (.path (wholeOf name)) (.one (Place.binding d.f.act name)) :=
      RowComparison.direct (by simp [wholeOf]) rfl
    have sep := moveVersusRef (c := d.context) pairs arg loc member
    refine .inr ⟨.inr ⟨none, take.put⟩, ?_⟩
    rw [take.binding]
    exact (RowComparison.compare facts left right).2.2 (by simp [overlapsLoc]; exact sep)

/-- The boundary types the selection from the root declarations. A
fitting value supplies the read needed for the frame's type judgment. -/
theorem TargetAt.of_fit {tc : TypeCells Ty} {rt : Root → Option Ty}
    {q : Place} {t : Ty} (bound : FrameStep.Bound before)
    (addr : RowEdit.addressTy tc before rt q = some t)
    (fit : holdsFitExcept tc before t q [] = true) : TargetAt tc before rt t q := by
  obtain ⟨w, get⟩ := FirstEvent.owned_fit fit
  refine ⟨(rel_placeExists_of_get ?_ get).1, fit, EntriesTyped.typed_of_address addr ⟨_, get⟩⟩
  intro r hr
  cases r with
  | binding act name => exact List.contains_iff_mem.mpr (bound act name hr)
  | _ => rfl

theorem SelectionAt.of_fit {tc : TypeCells Ty} {rt : Root → Option Ty}
    {x : Sel} {t : Ty} (bound : FrameStep.Bound before)
    (typed : RowEdit.selectionTyped tc before rt t x = true)
    (fit : ∀ q ∈ x.places, ∀ u, RowEdit.addressTy tc before rt q = some u →
      holdsFitExcept tc before u q [] = true) : SelectionAt tc before rt t x := by
  cases x with
  | one q =>
    have addr : RowEdit.addressTy tc before rt q = some t := beq_iff_eq.mp typed
    exact TargetAt.of_fit bound addr (fit q List.mem_cons_self _ addr)
  | elems base es =>
    obtain ⟨_, a, _, _, he, _, elems⟩ := RowEdit.range_types typed
    exact ⟨(Bool.and_eq_true_iff.mp typed).2, a, rangeElem_eq he,
      fun q hq => TargetAt.of_fit bound (elems q hq) (fit q hq _ (elems q hq))⟩

/-- A word position whose value fits is what an argument may be placed at. -/
theorem PlacedAt.of_word {tc : TypeCells Ty} {rt : Root → Option Ty} {q : Place}
    (word : RowEdit.wordPos tc before rt q = true) (there : before.placeExists q = true)
    (fit : holdsFitExcept tc before tc.word q [] = true) : PlacedAt tc before rt tc.word (.one q) := by
  obtain ⟨w, get⟩ := FirstEvent.owned_fit fit
  by_cases const : ∃ c, q.root = .constant c
  · obtain ⟨c, root⟩ := const
    exact Or.inl ⟨there, fit, by simp [typedAt, root]⟩
  obtain ⟨z, ws, T, rfl, path, addr⟩ := wordPos_iff.mp word
  obtain ⟨v, value, _⟩ := copiedParent (q := z) (path := ws) get (ov_covers_refl _)
  exact Or.inr ⟨_, rfl, there, fit, wordTyped_of_storage path (EntriesTyped.typed_of_address addr ⟨_, value⟩)
    (fun c root => const ⟨c, root⟩) (RowEdit.address_some rfl addr)⟩

/-- What tells the length of selected entries outside every frozen value places it
for an argument. -/
private theorem LengthsPlaced.of_held {pre : List (Ev Ty)} {p : RPlace Ty} (cut : d.boundary pre before prior)
    {rt : Root → Option Ty} (agree : ∀ r : Root, r.isFrozen = false → rt r = d.R.rootTy d.st.frames before r)
    (h : CallReplay.LengthsHeld d.R.tc (d.R.val d.m d.f) before rt d.f.act p) :
    LengthsPlaced d.context (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before) d.f.act p := by
  intro n i b es step pick nf
  have len := h n i b es step pick
  rw [RowEdit.lengthPlace_root (q := b.below [Layout.lengths, es.length]) (agree _ nf)] at len
  obtain ⟨_, m, _, _, _, ⟨_, small⟩, value⟩ := lengthPlace_iff.mp len
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  obtain ⟨_, path, _⟩ := cut.2.2
  have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
  refine PlacedAt.of_word (lengthPlace_word len) (rel_placeExists_of_get ?_ value).1
    (RowHeldFit.holdsFit_mk (k := 1) value (number_fits law small _))
  intro r hr
  cases r with
  | binding act name => exact List.contains_iff_mem.mpr (bound act name hr)
  | _ => rfl

omit [DecidableEq Ty] in
/-- The parents of a place that exists hold values. -/
theorem slotsReady_parent {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {z : Place} {ws : Path}
    (below : ws ≠ []) (there : s.placeExists (z.below ws) = true) : SlotsReady tc s rt z := by
  intro x cover
  obtain ⟨root, tail, path⟩ := ov_covers_iff.mp cover
  have held := RowHeldFit.ancestors there x.path.length (by
    have pos := List.length_pos_iff.mpr below
    simp only [Place.below, ← path, List.length_append]
    omega)
  have eq : (⟨(z.below ws).root, (z.below ws).path.take x.path.length⟩ : Place) = x := by
    obtain ⟨r, l⟩ := x
    simp only at root path
    simp only [Place.below, Place.mk.injEq]
    exact ⟨root, by rw [← path, List.append_assoc]; exact List.take_left' rfl⟩
  rw [eq] at held
  exact .inl held

/-- A target in the calling activation, or a place of its root, is reached from a live owner.
Use the location of the holder itself to find that owner, then the
extended location to exclude moving it during this call. The physical
walk starts in the recovered value, before a possible marked take. -/
private theorem CheckedCall.localHolder {G : TargetMap}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (initial : FirstOperand d before e)
    (output : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs) e).1)
    (row : RowEventsAgreeShared)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (live : LiveTargets.TargetsLive (stateBeforeLast d.context d.input d.node.evs))
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    {g : Holder Ty} {xs : List (StepR Ty)} {l : Loc Ty} {x : Sel} {q w : Place} {u : Ty}
    (passed : Arg.ref ⟨.binding g.name, .deref :: xs⟩ ∈ callActuals e)
    (mem : g ∈ (stateBeforeLast d.context d.input d.node.evs).holders)
    (valid : g.invalid = none) (hl : l ∈ g.targets)
    (chosen : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l x)
    (target : w ∈ x.places) (same : w.root = q.root)
    (addr : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some u)
    (inside : outsideAct d.f.act q ≠ true)
    (ready : SlotsReady d.R.tc before (d.R.rootTy d.st.frames before) q) :
    holdsFitExcept d.R.tc before u q [] = true := by
  obtain ⟨name, hr⟩ : ∃ name, q.root = .binding d.f.act name := by
    cases eq : q.root with
    | binding act name =>
      have same : act = d.f.act := by simpa [outsideAct, eq] using inside
      exact ⟨name, by rw [same]⟩
    | _ => simp [outsideAct, eq] at inside
  have root := localSelectionRoot chosen.resolved chosen.holds target
    (Bool.and_eq_true_iff.mp facts.held).1 (same.trans hr)
  have loc : l.extend xs ∈ resolve (stateBeforeLast d.context d.input d.node.evs)
      ⟨.binding g.name, .deref :: xs⟩ := by
    simp only [resolve, good.holders.lookup mem]
    exact List.mem_map_of_mem hl
  obtain ⟨a, ha, _⟩ := Option.bind_eq_some_iff.mp addr
  have rt : d.R.rootTy d.st.frames before (.binding d.f.act name) = some a := by
    rw [← hr]
    exact ha
  have decl : d.b.decl? name = some (a, .own) := by
    obtain ⟨_, frames⟩ := d.running.2.2.2.2.2
    cases hd : d.b.decl? name with
    | none => simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, hd] at rt
    | some pair =>
      obtain ⟨t, mode⟩ := pair
      cases mode with
      | ref => simp [Realized.rootTy, stackRootTy, frames, d.point, d.body, hd] at rt
      | own =>
        have eq : t = a := by simpa [Realized.rootTy, stackRootTy, frames, d.point, d.body, hd] using rt
        rw [eq]
  have full := h.localArgument (d := d) last callee cut initial output row passed loc
    ((LiveTargets.root_extend l xs).trans root) decl (live g mem valid l hl name root)
  have whole : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before)
      (Place.binding d.f.act name) = some a := by
    simp [RowEdit.addressTy, Place.binding, rt, RowEdit.route]
  have cover : (Place.binding d.f.act name).covers q = true :=
    ov_covers_iff.mpr ⟨hr, q.path, rfl⟩
  exact (full.follow facts.cells whole cover addr ready).1.fits

/-- What `CheckedCall.argumentRoots` asks of each holder a call passes,
outside every frozen value read in the store at the boundary before the call's event: a place in an
older activation holds a fitting value, and any other place exists and
is held or in its storage's window. A descriptor word exists, and one in an
older activation holds a value of the word's type. -/
def PassedReady (d : RowContext C P Ty) (e : Ev Ty) (before : Store) (G : TargetMap) : Prop :=
  ∀ (g : Holder Ty) (xs : List (StepR Ty)),
    Arg.ref ⟨.binding g.name, .deref :: xs⟩ ∈ callActuals e →
    g ∈ (stateBeforeLast d.context d.input d.node.evs).holders → g.invalid = none →
    .deref ∉ xs → ∀ l ∈ g.targets, ∀ x,
    (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x → x.inFrozen = false →
    RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l x →
    ∀ q ∈ x.places,
      (∀ u, RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some u →
        if outsideAct d.f.act q && !q.root.isConstant then holdsFitExcept d.R.tc before u q [] = true
        else before.placeExists q = true ∧ (before.holds q = true ∨
          slotFilled d.R.tc before (d.R.rootTy d.st.frames before) q = true)) ∧
      (RowEdit.wordPos d.R.tc before (d.R.rootTy d.st.frames before) q = true →
        before.placeExists q = true ∧ (outsideAct d.f.act q = true → q.root.isConstant = false →
          holdsFitExcept d.R.tc before d.R.tc.word q [] = true))

/-- Use the holder's actual selection at the last boundary, even for
a reference invalidated by the call. A local or a constant needs only
existence and slot evidence. For an older activation use the fit at
the selected place itself. An empty range needs only its base check. -/
theorem CheckedCall.argumentRoots {G : TargetMap}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (cut : d.boundary d.node.evs.dropLast before prior)
    (initial : FirstOperand d before e)
    (output : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs) e).1)
    (row : RowEventsAgreeShared)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (live : LiveTargets.TargetsLive (stateBeforeLast d.context d.input d.node.evs))
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (source : PassedReady d.toRowContext e before G) :
    ArgumentRoots d.context before (d.R.rootTy d.st.frames before) d.f.act
      (stateBeforeLast d.context d.input d.node.evs) (callActuals e) := by
  constructor
  · intro i x u xs actual decl live nd
    have loc : Loc.path ⟨.binding x, xs⟩ ∈
        resolve (stateBeforeLast d.context d.input d.node.evs) ⟨.binding x, xs⟩ := by
      cases xs with
      | nil => exact List.mem_cons_self
      | cons a xs =>
        cases a <;> first | exact List.mem_cons_self | exact (nd List.mem_cons_self).elim
    exact h.localArgument (d := d) last callee cut initial output row
      (List.mem_of_getElem? actual) loc rfl decl live
  · intro i g t xs actual decl mem valid nd
    change d.b.decl? g.name = some (t, .ref) at decl
    obtain ⟨x, lookup, located⟩ := RowComparison.holder good shared mem valid
    have passed := List.mem_of_getElem? actual
    obtain ⟨v, root, sel⟩ := Option.bind_eq_some_iff.mp lookup
    refine ⟨v, x, root, sel, fun out => ?_⟩
    obtain ⟨l, hl, chosen⟩ := located out
    have values := source g xs passed mem valid nd l hl x lookup out chosen
    have targets : v.targets = some x.places := by
      cases v <;> simp [Held.sel?] at sel <;> subst x <;> rfl
    have hit := List.all_eq_true.mp shared g mem
    simp only [valid, Option.isSome_none, Bool.false_or, root, targets, Bool.or_eq_true, Bool.and_eq_true] at hit
    have side : v.intoFrozen = x.inFrozen := by
      cases v <;> simp [Held.sel?] at sel <;> subst x <;> rfl
    have hit := hit.resolve_left (by rw [side, out]; exact fun h => Bool.noConfusion h.1)
    obtain ⟨u, y, declared, picked, placed⟩ := qualified_placed hit.1
    obtain rfl : t = u := congrArg Prod.fst (Option.some.inj (decl.symm.trans declared))
    obtain rfl : x = y := Option.some.inj (sel.symm.trans picked)
    obtain ⟨_, path, _⟩ := cut.2.2
    have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
    by_cases typed : RowEdit.selectionTyped d.R.tc before (d.R.rootTy d.st.frames before) t x = true
    · refine Or.inl (SelectionAt.of_fit bound typed ?_)
      intro q target u addr
      have evidence := (values q target).1 u addr
      split at evidence
      · exact evidence
      rename_i here
      have ready := slotsReady_of_exists evidence.1 evidence.2
      cases constant : q.root.isConstant with
      | true => exact (RowDone.constantTarget (d := d) cut facts.cells constant addr ready).1.fits
      | false =>
        exact h.localHolder (d := d) last callee cut initial output row good live facts
          passed mem valid hl chosen target rfl addr (by simpa [constant] using here) ready
    -- a descriptor word: what it belongs to is an outer place, a constant's part or
    -- reached from a live owner, and fits there
    cases x with
    | elems base es =>
      rw [selectionPlaced_elems] at placed
      exact absurd placed typed
    | one q =>
      rcases selectionPlaced_one.mp placed with addr | ⟨ty, word⟩
      · exact absurd (by simp [RowEdit.selectionTyped, addr]) typed
      subst ty
      obtain ⟨there, outer⟩ := (values q List.mem_cons_self).2 word
      refine PlacedAt.of_word word there ?_
      obtain ⟨z, ws, T, rfl, path, addr⟩ := wordPos_iff.mp word
      have ready : SlotsReady d.R.tc before (d.R.rootTy d.st.frames before) z :=
        slotsReady_parent (wordPath_ne path) there
      cases constant : z.root.isConstant with
      | true =>
        exact RowHeldFit.word_fit facts.cells path
          (RowDone.constantTarget (d := d) cut facts.cells constant addr ready).1.fits
      | false =>
        by_cases out : outsideAct d.f.act z = true
        · exact outer out constant
        · exact RowHeldFit.word_fit facts.cells path
            (h.localHolder (d := d) last callee cut initial output row good live facts
              passed mem valid hl chosen (q := z) List.mem_cons_self rfl addr out ready)

omit [DecidableEq Ty] in
/-- The place of a consumed argument is one the call names. -/
private theorem consumed_place {q : RPlace Ty} (callee : e.callee = some (fa, ws))
    (member : Arg.own (.use q .move) ∈ callActuals e) : q ∈ e.places := by
  have operand : Leaf.use q .move ∈ ownOperands (callActuals e) :=
    List.mem_filterMap.mpr ⟨_, member, rfl⟩
  cases e with
  | call => exact RowKeyEdits.operand_place (m := .move) operand
  | update => exact RowKeyEdits.operand_place (m := .move) operand
  | _ => simp [Ev.callee] at callee

/-- The call compared each location of a key set or handle a reference argument
stands on with every argument it consumes (`argSetsApart`) [EFF-5]. -/
private theorem RowDone.consumedApart (last : d.node.evs.getLast? = some e)
    (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb) {p : RPlace Ty}
    (passed : Arg.ref p ∈ callActuals e) {k : Loc Ty}
    (dep : k ∈ supportsOf (stateBeforeLast d.context d.input d.node.evs) p) {q : RPlace Ty}
    (consumed : (true, q) ∈ e.argPlaces d.context) :
    ∀ l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) q,
      overlapsLoc d.context.tc d.context.proves l k = false := by
  obtain ⟨_, _, _, _, _, _, _, compared, _⟩ := d.reached.1
  unfold refArgsApart at compared
  have all := atLastEvent (R := d.R) compared d.body d.atNode d.state last
  obtain ⟨rows, writes, row⟩ : ∃ rows writes, e.calledRow d.R.prog = some (rows, writes) := by
    cases e with
    | call f args w dest tail =>
      cases tail with
      | true => simp [Ev.callee] at callee
      | false =>
        simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
        obtain ⟨rfl, _⟩ := callee
        exact ⟨substRow cb args 0, w, by simp [Ev.calledRow, body]⟩
    | update _ f args w =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
      obtain ⟨rfl, _⟩ := callee
      exact ⟨substRow cb args 1, w, by simp [Ev.calledRow, body]⟩
    | _ => simp [Ev.callee] at callee
  simp only [row] at all
  have sets := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp all).1).1
  unfold argSetsApart at sets
  simp only [List.all_eq_true] at sets
  have reference : p ∈ e.refArgs := by
    cases e with
    | call => exact List.mem_filterMap.mpr ⟨_, passed, rfl⟩
    | update => exact List.mem_filterMap.mpr ⟨_, passed, rfl⟩
    | _ => simp [Ev.callee] at callee
  intro l hl
  have apart := sets p reference k dep q
    (List.mem_append_right _ (List.mem_filterMap.mpr ⟨(true, q), consumed, by simp⟩)) l hl
  exact (Bool.not_eq_true' _).mp apart

/-- The boundary witnesses share the row's targets in the store there. -/
theorem RowDone.sharedAt (d : RowDone C P Ty) {pre : List (Ev Ty)}
    {G : TargetMap} {u : Store} {prior : List RowEvent}
    (hg : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store)
      d.b d.f.act G d.input = true)
    (cut : d.boundary pre u prior) :
    targetsShared d.R.tc (d.R.val d.m d.f) u (d.R.rootTy d.st.frames u) d.b d.f.act G
      (d.captures pre).input = true := by
  apply List.all_eq_true.mpr
  intro h hm
  cases hi : h.invalid with
  | some _ => simp
  | none =>
    rcases RowShares.rowBoundaryWitnesses C P Ty d G hg _ _ _ cut h hm hi with
      ⟨v, root, inside, ref⟩ | ⟨w, ⟨root, targets, member, holds, qual, known⟩, below⟩
    · obtain ⟨ts, targets⟩ : ∃ ts, v.targets = some ts := by
        cases v with
        | owned => cases inside
        | ref => exact ⟨_, rfl⟩
        | range => exact ⟨_, rfl⟩
      simp [root, targets, inside, ref]
    · simp only [Option.isSome_none, Bool.false_or, root, targets, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
      exact .inr ⟨qual, w.loc, member, ⟨holds, known⟩, below⟩

/-- So before the last event, in the state the calls are judged in. -/
private theorem RowDone.sharedAtCut (d : RowDone C P Ty)
    {G : TargetMap} {u : Store} {prior : List RowEvent}
    (hg : targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store)
      d.b d.f.act G d.input = true)
    (cut : d.boundary d.node.evs.dropLast u prior) :
    targetsShared d.R.tc (d.R.val d.m d.f) u (d.R.rootTy d.st.frames u) d.b d.f.act G
      (stateBeforeLast d.context d.input d.node.evs) = true := by
  unfold stateBeforeLast
  rw [← (d.toRowRun.capturePositions _).2.2.1]
  exact d.sharedAt hg cut

/-- A reference argument reaches the callee with every key set it depends on
live. Each was live at the boundary before the call's event (`backed`), and the call's own accesses clear only what it
consumes, which covers none of them: a key set of an argument of the caller
lies outside the activation (`RowKeySets.entry_apart`), and the call compared
every other one with what it consumes [EFF-5, PRE-1]. -/
private theorem CheckedCall.argumentKeysLive
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (cut : d.boundary d.node.evs.dropLast before prior)
    (backed : ∀ g ∈ (d.captures d.node.evs.dropLast).input.holders, g.invalid = none →
      ∃ w, RowHolds d.toRowRun g before prior w ∧ selectorRootsLive before w.held = true)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    {i : Nat} {name : String} {p : RPlace Ty} {v : Held} {t : Ty} (actual : (callActuals e)[i]? = some (.ref p))
    (param : cb.params[i + callOffset e]? = some (name, t, BindMode.ref))
    (typed : TypedArgument d.context t p)
    (arg : SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) p v) : selectorRootsLive d.store v = true := by
  have passed := List.mem_of_getElem? actual
  have origin := h.origin actual typed arg
  obtain ⟨rt, z, found⟩ := h.argumentBefore (d := d) last callee body cut actual param typed arg
  have nd := (origin.ready good).1
  have stEq : (d.captures d.node.evs.dropLast).input = stateBeforeLast d.context d.input d.node.evs :=
    (d.toRowRun.capturePositions _).2.2.1
  have events : d.node.evs = d.node.evs.dropLast ++ [e] := split_last last
  have noBegin := RowDone.callNoBegin (d := d) last callee
  obtain ⟨G, shared⟩ := d.shared
  have targets : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true :=
    d.sharedAtCut shared.1 cut
  have reference : p ∈ e.refArgs := by
    cases e with
    | call => exact List.mem_filterMap.mpr ⟨_, passed, rfl⟩
    | update => exact List.mem_filterMap.mpr ⟨_, passed, rfl⟩
    | _ => simp [Ev.callee] at callee
  have span := RowDone.callSpan (d := d) last callee cut
  suffices misses : ∀ q ∈ v.selectors, ∀ a : RowAccess d.toRowRun, (d.captures d.node.evs.dropLast).accesses ≤
      (RowEvent.accesses a.prior).length → a.before ≠ a.after → a.access.writes = true →
        a.access.place.covers q = false by
    have heads : ∀ q ∈ v.selectors, ∀ P : Option Held → Prop,
        (∀ x y, RowKept.SameHead x y → P x → P y) → P (before.get? q) → P (d.store.get? q) := by
      intro q hq P through start
      apply span.forward (fun s => P (s.get? q)) start
      intro a lo _ old
      by_cases same : a.before = a.after
      · rw [← same]
        exact old
      rcases RowKept.edit_of_advance a.advance with eq | ⟨writes, edit, _⟩
      · exact absurd eq same
      exact through _ _ (edit.head (by rw [misses q hq a lo same writes]; exact Bool.false_ne_true)) old
    have frozen : d.store.frozenRoots = before.frozenRoots :=
      span.forward (fun s => s.frozenRoots = before.frozenRoots) rfl
        fun a _ _ prev => (RowEdit.advance_frozen a.advance).trans prev
    refine Anchors.live_iff.mpr ⟨fun q hq => ?_, ?_⟩
    · refine heads q hq (fun x => selectorBacked x = true) (fun _ _ same old => same.backed old) ?_
      rcases List.mem_append.mp (found.keys q hq) with own | crossed
      · cases origin with
        | own _ _ _ _ _ plain | constant _ _ _ _ plain =>
          rw [direct_selectors plain (fun _ eq => by cases eq)] at own
          cases own
        | holder g _ xs hd hg hv _ _ =>
          obtain ⟨w, sel, live⟩ := backed g (by rw [stEq]; exact hg) hv
          change q ∈ ((before.root? (.binding d.f.act g.name)).map Held.selectors).getD [] at own
          rw [sel.root] at own
          exact Anchors.backed_of live own
      · obtain ⟨_, ⟨o, get⟩, _⟩ := FrozenBindings.crossed_typed (c := d.context) nd (fun _ _ => rfl) found.fresh crossed
        rw [get]
        rfl
    · obtain ⟨sel, picked, _⟩ := arg.walk.concrete
      refine FrozenBindings.formed_anchored (c := d.context)
        (Bool.and_eq_true_iff.mp (rowHeldWellFormed C P Ty d.toRowContext)).2 nd (arg.formed.trans picked) picked
        arg.keys fun held starts => ?_
      cases origin with
      | own _ _ _ _ _ plain =>
        rcases starts with ⟨r, hr, _⟩ | ⟨_, root, _⟩
        · obtain ⟨_, eq, _⟩ := RowBinding.holder_shape hr
          cases eq
          exact absurd List.mem_cons_self plain
        · cases root
      | constant _ _ _ _ plain =>
        rcases starts with ⟨r, hr, _⟩ | ⟨_, root, _⟩
        · obtain ⟨_, eq, _⟩ := RowBinding.holder_shape hr
          cases eq
        · cases root
      | holder g _ xs hd hg hv _ _ =>
        have inherits := fun q hq => FrozenBindings.start_inherited (q := q) starts hq
        rcases starts with ⟨r, hr, stored⟩ | ⟨_, root, _⟩
        · obtain ⟨_, eq, _⟩ := RowBinding.holder_shape hr
          cases eq
          obtain ⟨w, sel, live⟩ := backed g (by rw [stEq]; exact hg) hv
          have same : before.root? (.binding d.f.act g.name) = d.store.root? (.binding d.f.act g.name) :=
            found.starts _ _ rfl
          obtain rfl : held = w.held := Option.some.inj (stored.symm.trans (same.symm.trans sel.root))
          refine Anchors.anchored_moved (fun q hq _ o get => ?_) (.of_roots frozen) (Anchors.live_iff.mp live).2
          exact heads q (by rw [arg.keys]; exact List.mem_append_left _ (inherits q hq))
            (fun x => x = some (.owned (.handle o))) (fun _ _ same old => same.handle old) get
        · cases root
  intro q hq a lo same writes
  have key := found.keys q hq
  have nf := a.advance.unfrozen (Access.not_read writes)
  rcases KeySetCalls.argument_keyed (d := d) shared noBegin events cut reference
      (KeySetCalls.typed_direct typed.referent) nd found.agree found.fresh key with frozen | entry | ⟨k, dep, selects⟩
  · cases hit : a.access.place.covers q with
    | false => rfl
    | true =>
      rw [(ov_covers_iff.mp hit).1, nf] at frozen
      cases frozen
  · exact RowKeySets.entry_apart d.toRowContext shared.2.2 a writes entry
  rw [stEq] at dep
  have apart {r : RPlace Ty} {l : Loc Ty} {x : Sel} (consumed : (true, r) ∈ e.argPlaces d.context)
      (named : r ∈ e.places) (hl : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) r)
      (left : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G l x)
      (mem : a.access.place ∈ x.places) : a.access.place.covers q = false :=
    KeySetCalls.dependency_missed (d := d) events cut named (by rw [stEq]; exact hl) left mem nf selects
      (RowDone.consumedApart (d := d) last callee body passed dep consumed l hl)
  rcases CallAccess.classify (r := d.toRowRun) (split_last last) callee a lo with
    read | ⟨index, _, _, r, f, xs', ws', eq, mark, take⟩ | ⟨r, member, _, take⟩
  · exact absurd read same
  · subst e
    have atNode : nodeAt? d.R.tc d.R.prog d.R.pr d.fn d.j = some (d.context, d.input, d.node) := by
      simp [nodeAt?, d.body, Realized.ins_of_stateAt d.body d.state, d.atNode, RowRun.context, ctxAt]
    have ready := updateReady (accepted_last_event d.reached.1.1 atNode last)
    obtain ⟨l, hl, x, mem, left⟩ :=
      CallAccess.selectedTake (d := d.toRowContext) (split_last last) cut good targets ready index take
    exact apart (by simp [Ev.argPlaces, mark]) (List.mem_append.mpr (.inl List.mem_cons_self)) hl left mem
  · have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
    have empty := (lastCallChecks formed (d.reached.comparedArguments d.body d.atNode d.state) last callee).2
    obtain ⟨_, ty, _⟩ := take.typed
    obtain ⟨name, _, rfl⟩ := h.movedBinding empty member ty
    have left : RowComparison.Selected d.R.tc (d.R.val d.m d.f) before d.f.act G
        (.path (wholeOf name)) (.one (Place.binding d.f.act name)) :=
      RowComparison.direct (by simp [wholeOf]) rfl
    have consumed : (true, wholeOf name) ∈ e.argPlaces d.context := by
      cases e with
      | call => exact List.mem_filterMap.mpr ⟨_, member, by simp⟩
      | update => exact List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨_, member, by simp⟩)
      | _ => simp [Ev.callee] at callee
    exact apart consumed (consumed_place callee member) (by simp [resolve, wholeOf]) left
      (by rw [take.binding]; exact List.mem_singleton_self _)

omit [Code C P] [DecidableEq Ty] in
private theorem passes_of_callee {prog : OwnProgram Ty} {cb : Body Ty} (callee : e.callee = some (fa, ws))
    (body : prog[fa]? = some cb) : PassesArgs prog e cb (callActuals e) (callOffset e) := by
  cases e with
  | call f args w dest tail =>
    cases tail with
    | true => simp [Ev.callee] at callee
    | false =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
      obtain ⟨rfl, _⟩ := callee
      exact .inl ⟨f, w, dest, false, rfl, rfl, body⟩
  | update q f args w =>
    simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
    obtain ⟨rfl, _⟩ := callee
    exact .inr ⟨q, f, w, rfl, rfl, body⟩
  | _ => simp [Ev.callee] at callee

/-- A call's reference argument selects, where the row ends, what its
parameter may receive: a part of the parameter's type or, for a parameter the
callee's row does not write, a descriptor word. The argument's own snapshot
places it, and each later access of the event writes a binding the selection
lies apart from (`CheckedCall.argumentEdits`), a range by its base even where
it has no element. -/
theorem CheckedCall.argumentPlaced {G : TargetMap}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    {i : Nat} {name : String} {p : RPlace Ty} {t : Ty} {v : Held}
    (actual : (callActuals e)[i]? = some (.ref p))
    (param : cb.params[i + callOffset e]? = some (name, t, BindMode.ref))
    (typed : TypedArgument d.context t p)
    (arg : SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) p v) :
    ∃ z, v.sel? = some z ∧
      argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) cb name t z = true ∧
      ∀ r : Root, rangeHeldOk (r, v) = true := by
  obtain ⟨now, z, snapshot, source, placed⟩ := d.toRowWhole.referenceSource last callee body actual param
  have origin := h.origin actual typed arg
  have eval := h.evaluation (d := d) last callee cut i snapshot
    (rt := d.typesIn now (d.captures d.node.evs.dropLast) p) fun _ => d.toRowRun.typesIn_of
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  obtain ⟨sel, formed, _⟩ := origin.replay (d := d) cut eval law source arg
  obtain ⟨nd, valid⟩ := origin.ready good
  have edits := h.argumentEdits (d := d) last callee cut good shared facts (List.mem_of_getElem? actual)
    (RowComparison.operand (c := d.context) good shared (RowBinding.boundary_ranges cut) nd valid (formed.trans sel))
  obtain ⟨start, _⟩ := CallAccess.bounds (r := d.toRowRun) (split_last last) callee i
  have noBegin := callBeginsNothing (d := d) last callee
  have types := spanTypes (d := d) noBegin eval.last
  have early := spanTypes (d := d) noBegin eval.first
  refine ⟨z, sel, ?_, fun r => ?_⟩
  rotate_left
  · cases v with
    | owned | ref => rfl
    | range b es =>
      obtain rfl := Option.some.inj sel
      rw [selectionPlaced_elems] at placed
      exact (Bool.and_eq_true_iff.mp placed).2
  cases side : z.inFrozen with
  | true => exact Bool.or_eq_true_iff.mpr (.inl side)
  | false =>
  rw [RowEdit.selectionPlaced_root (z := z) (d.toRowRun.typesIn_of side)] at placed
  have atNow : argPlaced d.R.tc now (d.R.rootTy d.st.frames now) cb name t z = true := by
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    cases written : cb.writesParam name with
    | false => exact Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨by simp, placed⟩))
    | true =>
      refine Bool.or_eq_true_iff.mpr (.inl ?_)
      cases z with
      | elems b es => rwa [selectionPlaced_elems] at placed
      | one q =>
        rcases selectionPlaced_one.mp placed with addr | ⟨_, word⟩
        · simp [RowEdit.selectionTyped, addr]
        exfalso
        have same : RowEdit.wordPos d.R.tc now (d.R.rootTy d.st.frames now) q =
            RowEdit.wordPos d.R.tc before (d.R.rootTy d.st.frames now) q := by
          refine eval.first.forward (fun s => RowEdit.wordPos d.R.tc s (d.R.rootTy d.st.frames now) q =
            RowEdit.wordPos d.R.tc before (d.R.rootTy d.st.frames now) q) rfl fun a lo hi prev => ?_
          rcases edits a lo (Nat.lt_of_lt_of_le hi eval.first.within) with same | ⟨edit, clear⟩
          · rw [← same]
            exact prev
          rcases edit with same | ⟨w, put⟩
          · rw [← same]
            exact prev
          rcases a.unmoved_or_unfrozen with same | nf
          · rw [← same]
            exact prev
          refine (RowEdit.wordPos_put put fun cover => ?_).trans prev
          have over := ov_unfrozen nf (clear.1 _ List.mem_cons_self q List.mem_cons_self)
          simp [Place.overlaps, cover] at over
        have strict := d.argument_strict (split_last last) (passes_of_callee callee body) actual param written cut
          (by rw [(d.toRowRun.capturePositions _).2.2.1]; exact valid)
          eval.first.within snapshot source side (formed.trans sel)
          (fun word => by rw [← early, ← same]; exact word)
        rw [strict] at word
        cases word
  rw [types]
  refine eval.last.forward (fun s => argPlaced d.R.tc s (d.R.rootTy d.st.frames now) cb name t z = true) atNow
    fun a lo hi placedNow => ?_
  rcases eval.following a lo hi with same | ⟨whole, put⟩
  · rw [← same]
    exact placedNow
  · rcases edits a (Nat.le_trans (Nat.le_trans start (Nat.le_add_right _ _)) lo) hi with same | ⟨_, clear⟩
    · rw [← same]
      exact placedNow
    · rcases a.unmoved_or_unfrozen with same | nf
      · rw [← same]
        exact placedNow
      have covers : ∀ q : Place, a.access.place.root = q.root → a.access.place.covers q = true := by
        intro q eq
        exact ov_covers_iff.mpr ⟨eq.symm, by rw [whole]; exact ⟨q.path, rfl⟩⟩
      have other : (RowOperands.anchor z).root ≠ a.access.place.root := by
        intro eq
        cases z with
        | one q =>
          have over : a.access.place.overlaps q = true := by
            unfold Place.overlaps
            simp [covers q eq.symm]
          rw [ov_unfrozen nf (clear.1 _ List.mem_cons_self q List.mem_cons_self)] at over
          cases over
        | elems b es =>
          have under := ov_unfrozen nf (clear.2.1 a.access.place List.mem_cons_self b (by simp [Sel.base?]))
          rw [covers b eq.symm] at under
          cases under
      obtain ⟨_, set, _⟩ := FrameStep.put_root put
      have same : a.after.root? (RowOperands.anchor z).root = a.before.root? (RowOperands.anchor z).root := by
        rw [set, Store.root?_setRoot_other _ _ other]
      show argPlaced d.R.tc a.after (d.R.rootTy d.st.frames now) cb name t z = true
      unfold argPlaced
      rw [RowOperands.typed_congr same, RowOperands.placed_congr same]
      exact placedNow

/-- An argument that selects in a frozen object's value: the value fits the type
its object was created at, and so does what the argument's steps select there
from a place the value has. A reference it starts at selects such places. -/
private theorem ArgumentAt.frozenReference {p : RPlace Ty} {v : Held} {t : Ty} {rt : Root → Option Ty} {z : Sel}
    (found : ArgumentAt d before p v t rt z) (side : z.inFrozen = true)
    (cut : d.boundary d.node.evs.dropLast before prior) (parts : namesPart p = false)
    (starts : ∀ x, RowOperands.startSel d.context before d.f.act [] p = some x →
      (∀ q ∈ x.places, q.root.isFrozen = false) ∨
        ∃ g ∈ (stateBeforeLast d.context d.input d.node.evs).holders, g.invalid = none ∧
          (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x)
    (selected : ∀ g ∈ (stateBeforeLast d.context d.input d.node.evs).holders, g.invalid = none →
      ∃ w, RowHolds d.toRowRun g before prior w ∧
        (w.held.intoFrozen = true → heldFits d.R.tc before [] d.b g.name w.held = true)) :
    ReferenceAt d.R.tc before (d.R.rootTy d.st.frames before) t v := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
  have sibsZ := RowBinding.placed_sibs (found.placed side)
  obtain ⟨_, path, _⟩ := cut.2.2
  have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
  have present : ∀ {q : Place} {w : Owned}, before.get? q = some (.owned w) → before.placeExists q = true := by
    intro q w get
    refine (rel_placeExists_of_get ?_ get).1
    intro r hr
    cases r with
    | binding act name => exact List.contains_iff_mem.mpr (bound act name hr)
    | _ => rfl
  have noPart : ∀ u w, StepR.part u w ∉ (writtenSteps d.context p).2 := by
    intro u w mem
    have whole : StepR.part u w ∈ p.steps := by
      unfold writtenSteps at mem
      split at mem
      · rename_i eq
        rw [eq]
        exact List.mem_cons_of_mem _ mem
      · exact mem
    have bad : namesPart p = true := List.any_eq_true.mpr ⟨_, whole, rfl⟩
    rw [parts] at bad
    cases bad
  have fresh := found.fresh
  unfold RowEdit.fresh at fresh
  rw [RowOperands.resolve_split, RowOperands.start_same] at fresh
  cases begin_ : RowOperands.startSel d.context before d.f.act [] p with
  | none =>
    rw [begin_, FormedFit.fold_none] at fresh
    cases fresh
  | some x =>
  rw [begin_] at fresh
  have target : ∀ q ∈ z.places, ∀ u, RowFormedStep.PlaceAt d.R.tc before rt u q →
      TargetAt d.R.tc before (d.R.rootTy d.st.frames before) u q := by
    intro q hq u typed
    have inside : q.root.isFrozen = true := (ov_place_frozen sibsZ hq).trans side
    obtain ⟨o, root⟩ : ∃ o, q.root = .frozen o := by
      cases hr : q.root <;> simp [hr, Root.isFrozen] at inside
      exact ⟨_, rfl⟩
    obtain ⟨T, hT⟩ := typed.rooted
    rw [root] at hT
    obtain ⟨w, value, fit⟩ := found.content o T hT
    have good : ∀ y : Place, y.root = .frozen o → before.placeExists y = true → before.holds y = true →
        FormedFit.Good d.R.tc before rt [] y := fun y hy there held => .within law hT value fit hy there held
    have whole : before.get? ⟨.frozen o, []⟩ = some (.owned w) := by simpa [Store.get?] using value
    have begin0 : ∀ y ∈ x.places, y.root = .frozen o → True ∧ FormedFit.Good d.R.tc before rt [] y := by
      intro y hy hr
      refine ⟨trivial, ?_⟩
      rcases starts x begin_ with out | ⟨g, gm, valid, stored⟩
      · have no := out y hy
        rw [hr] at no
        cases no
      obtain ⟨w, chosen, fits⟩ := selected g gm valid
      have hx : w.held.sel? = some x := by simpa [chosen.root] using stored
      have targets : w.targets = x.places :=
        Option.some.inj (chosen.places.symm.trans (RowFormedStep.held_parts hx).1)
      have sibs := RowComparison.stored_sibs (RowBinding.boundary_ranges cut) stored
      have into : w.held.intoFrozen = true := by
        have side : w.held.intoFrozen = x.inFrozen := by
          generalize w.held = held at hx
          cases held <;> simp [Held.sel?] at hx <;> subst hx <;> rfl
        rw [side, ← ov_place_frozen sibs hy, hr]
        rfl
      have fitw := fits into
      unfold heldFits at fitw
      split at fitw
      rotate_left
      · cases fitw
      simp only [hx, Bool.and_eq_true] at fitw
      obtain ⟨_, _, each⟩ := RowFormedStep.selFits_iff.mp fitw.1
      exact good y hr (List.all_eq_true.mp chosen.existsAt y (by rw [targets]; exact hy))
        (RowHeldFit.holds_of_fit (each y hy) (by simp [exemptUnder]))
    have there : RowEdit.lengthPlace d.R.tc before rt q = true → FormedFit.Good d.R.tc before rt [] q := by
      intro len
      obtain ⟨_, _, _, _, _, _, value⟩ := lengthPlace_iff.mp len
      exact .of_length law len (present value)
    obtain ⟨exists_, fits⟩ := FormedFit.good_at ((FormedFit.walk (F := fun y => y.root = .frozen o) (R := True) law
      (fun _ _ h => h)
      (fun o' h => by
        obtain rfl : o' = o := Root.frozen.inj h
        exact ⟨trivial, good _ rfl (present whole) (by simp [Store.holds, whole])⟩)
      (fun _ _ _ _ _ _ _ ex => by simp [exemptUnder] at ex) _ x fresh noPart begin0 q hq root).elim (·.2) there) typed
    exact ⟨exists_, fits, RowEdit.typedAt_frozen (fun _ => rfl) inside⟩
  refine PlacedAt.reference (sel := z) (.inl ?_) found.held
  have placed := found.placed side
  cases z with
  | one q => exact target q List.mem_cons_self t (selectionPlaced_one.mp placed)
  | elems b es =>
    rw [selectionPlaced_elems] at placed
    obtain ⟨_, a, _, _, he, _, elems⟩ := RowEdit.range_types placed
    exact ⟨(Bool.and_eq_true_iff.mp placed).2, a, rangeElem_eq he, fun q hq => target q hq a (.inl (elems q hq))⟩

/-- Start the full-fit walk before any argument is evaluated and
transport only its final selection across the reads and clears. -/
theorem CheckedCall.valuesAtCall {G : TargetMap} {fresh : ActId}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (selectedAt : RowBoundarySelected)
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (cut : d.boundary d.node.evs.dropLast before prior)
    (good : Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs))
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) before (d.R.rootTy d.st.frames before)
      d.b d.f.act G (stateBeforeLast d.context d.input d.node.evs) = true)
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    (bind : EntryBindings cb d.store fresh args)
    (roots : ArgumentRoots d.context before (d.R.rootTy d.st.frames before) d.f.act
      (stateBeforeLast d.context d.input d.node.evs) (callActuals e)) :
    ArgumentValues d.R.tc d.store (d.R.rootTy d.st.frames d.store) cb args := by
  have kept := RowDone.callTypesKept (d := d) last callee cut
  suffices refs : ∀ (i : Nat) name p t v, (callActuals e)[i]? = some (.ref p) →
      cb.params[i + callOffset e]? = some (name, t, BindMode.ref) →
      TypedArgument d.context t p → SelectedArgument d.context (d.R.val d.m d.f) d.store d.f.act
        (stateBeforeLast d.context d.input d.node.evs) p v →
      ReferenceAt d.R.tc d.store (d.R.rootTy d.st.frames d.store) t v by
    refine h.values bind refs ?_ (fun i _ p t v actual param typed arg =>
      h.argumentKeysLive (d := d) last callee body cut (fun g hg hv => by
        obtain ⟨w, sel, _, _, live, _⟩ := (selectedAt C P Ty d _ _ _ cut).2 g hg hv
        exact ⟨w, sel, live⟩) good actual param typed arg)
    intro i name p t q ks actual param written typed arg
    rcases refs i name p t _ actual param typed arg with part | word
    · exact part
    by_cases const : ∃ c, q.root = .constant c
    · obtain ⟨c, root⟩ := const
      exact ⟨word.present, word.fits, by simp [typedAt, root]⟩
    cases side : q.root.isFrozen with
    | true => exact ⟨word.present, word.fits, RowEdit.typedAt_frozen (fun _ => rfl) side⟩
    | false =>
    obtain ⟨z, sel, placed, _⟩ := h.argumentPlaced (d := d) last callee body cut good shared facts
      actual param typed arg
    obtain rfl : Sel.one q = z := Option.some.inj sel
    have none := RowEdit.wordPos_untyped
      (RowHeldFit.wordPos_of_typed (fun c root => const ⟨c, root⟩) word.word)
    simp [argPlaced, Sel.storage, side, written, RowEdit.selectionTyped, none] at placed
  rw [kept]
  intro i name p t v actual param typed arg
  obtain ⟨rt, x, found⟩ := h.argumentBefore (d := d) last callee body cut actual param typed arg
  have hx := found.held
  have ref : ReferenceAt d.R.tc before (d.R.rootTy d.st.frames before) t v := by
    cases side : x.inFrozen with
    | true =>
      refine found.frozenReference (d := d) side cut (h.formation actual).1
        (fun _ start => (h.origin actual typed arg).starts start) fun g hg hv => ?_
      obtain ⟨w, sel, _, _, _, fits⟩ := (selectedAt C P Ty d _ _ _ cut).2 g
        (by rw [(d.toRowRun.capturePositions _).2.2.1]; exact hg) hv
      exact ⟨w, sel, fits⟩
    | false =>
      exact h.reference facts.cells roots
        (RowDone.constantsBefore (d := d) cut (List.mem_of_getElem? d.body)) actual actual typed arg found.walk
        (LengthsPlaced.of_held (d := d) cut found.agree found.lengths) (RowBinding.boundary_ranges cut)
        fun y hy => by
          rw [← Option.some.inj (hx.symm.trans hy)]
          exact side
  obtain ⟨nd, valid⟩ := (h.origin actual typed arg).ready good
  obtain ⟨start, limit⟩ := CallAccess.bounds (r := d.toRowRun) (split_last last) callee 0
  obtain ⟨_, _, _, finish, _⟩ := d.finalBoundary
  have first := (d.toRowRun.position_of_boundary _ _ _ cut).2.2.2.1
  exact ref.advance (r := d) (i := (d.captures d.node.evs.dropLast).accesses)
    (j := (RowEvent.accesses d.events).length) hx
    ⟨first, finish.storeBefore, Nat.le_trans start (Nat.le_trans (Nat.le_add_right _ _) limit), Nat.le_refl _⟩
    (h.argumentEdits (d := d) last callee cut good shared facts (List.mem_of_getElem? actual)
      (RowComparison.operand (c := d.context) good shared (RowBinding.boundary_ranges cut) nd valid (found.formed.trans hx)))

theorem CheckedCall.rowBefore
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (cut : d.boundary d.node.evs.dropLast before prior)
    (entry : RowEntry) (i : Nat) (p : RPlace Ty) (v : Held)
    (row : RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb (callActuals e) (callOffset e) entry i p v) :
    resolveFormation d.context (d.R.val d.m d.f) before d.f.act [] p = v.sel? := by
  obtain ⟨_, param, typed⟩ := row.param
  obtain ⟨_, _, found⟩ := h.argumentBefore (d := d) last callee body cut row.actual param typed row.selection
  exact found.formed

end

/-- Before a call invalidates any holder, keep the same witness for both
the known prefix and the walk from its captured target. -/
theorem RowDone.sharedBeforeLast (d : RowDone C P Ty)
    {e : Ev Ty} (last : d.node.evs.getLast? = some e) :
    ∃ (G : TargetMap) (u : Store) (prior : List RowEvent),
      targetsShared d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store)
        d.b d.f.act G d.input = true ∧
      d.boundary d.node.evs.dropLast u prior ∧
      Joins.Good (fun _ => True) (stateBeforeLast d.context d.input d.node.evs) ∧
      targetsShared d.R.tc (d.R.val d.m d.f) u (d.R.rootTy d.st.frames u) d.b d.f.act G
        (stateBeforeLast d.context d.input d.node.evs) = true ∧
      RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store u d.f.act ∧
      ∀ name, rootSel u d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
  obtain ⟨G, hg⟩ := d.shares
  have hp : d.node.evs.dropLast <+: d.node.evs := ⟨[e], (split_last last).symm⟩
  obtain ⟨u, prior, cut⟩ := d.toRowRun.boundary_exists _ hp
  refine ⟨G, u, prior, hg, cut, ?_, d.sharedAtCut hg cut, d.comparisonAt cut⟩
  unfold stateBeforeLast
  rw [← (d.toRowRun.capturePositions _).2.2.1]
  exact RowEdit.prefix_good (d := d.toRowRun) hp

/-! ### The call projection -/

omit [DecidableEq Ty] in
/-- The written arguments and offset `RowCallApart` reads off an event that
calls are those the event's call checks. -/
private theorem callee_actuals {e : Ev Ty} {args : List (Arg Ty)} {off : Nat}
    (h : match (generalizing := false) e with
      | .call _ actual _ _ false => args = actual ∧ off = 0
      | .update _ _ actual _ => args = actual ∧ off = 1
      | _ => False) : args = callActuals e ∧ off = callOffset e := by
  cases e with
  | call f xs ws d tail =>
    cases tail with
    | true => exact h.elim
    | false => exact h
  | update p f xs ws => exact h
  | _ => exact h.elim

/-- A store has bindings of finitely many activations. -/
theorem unused_act (store : Store) :
    ∃ act : ActId, ∀ x v, (Root.binding act x, v) ∉ store.roots := by
  have bound : ∃ n : Nat, ∀ a x v, (Root.binding a x, v) ∈ store.roots → a.2 < n := by
    generalize store.roots = rs
    induction rs with
    | nil => exact ⟨0, fun _ _ _ h => by cases h⟩
    | cons r rs ih =>
      obtain ⟨n, h⟩ := ih
      obtain ⟨root, held⟩ := r
      let m := match root with
        | .binding a _ => a.2 + 1
        | _ => 0
      refine ⟨n + m, fun a x v hm => ?_⟩
      rcases List.mem_cons.mp hm with eq | hm
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        show a.2 < n + (a.2 + 1)
        omega
      · exact Nat.lt_of_lt_of_le (h a x v hm) (Nat.le_add_right _ _)
  obtain ⟨n, h⟩ := bound
  exact ⟨([], n), fun x v hm => Nat.lt_irrefl _ (h _ x v hm)⟩

/-- What the step of a row that ends in a call checks of the values it
passes, read from the row itself. The activation the values are bound in is
any the store does not use. -/
theorem RowDone.checkedCall (d : RowDone C P Ty) {entry resume : P}
    {bindings : List (String × Held)} {dests : List Place} {e : Ev Ty} {fa : Nat}
    {ws : List (RPlace Ty)} {cb : Body Ty}
    (ctl : d.ctl = .call entry bindings dests resume) (last : d.node.evs.getLast? = some e)
    (callee : e.callee = some (fa, ws)) (body : d.R.prog[fa]? = some cb) :
    (∃ fresh, EntryBindings cb d.store fresh bindings) ∧
      CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
        (stateBeforeLast d.context d.input d.node.evs) cb bindings (callActuals e) (callOffset e) := by
  have args := (stepLeaves_parts d.stepChecks.2).callArgsMatch
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at args ctrl
  obtain ⟨_, fa', e', ws', _, _, _, last', callee', names⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  have same : e' = e := Option.some.inj (last'.symm.trans last)
  rw [same] at callee'
  have target : fa' = fa := (Prod.mk.inj (Option.some.inj (callee'.symm.trans callee))).1
  rw [target] at names
  obtain ⟨accepted, _, _, typed, _, _, _, _, namesOk, _⟩ := d.reached.1
  obtain ⟨copies, _, checked⟩ := checked_call (c := d.context) last callee body
    (typed_last_event typed d.body d.atNode last)
    (accepted_last_event accepted d.toRowWhole.nodeAtNode last) args
  have mem := List.mem_of_getElem? body
  simp only [body, Option.map_some, Option.getD_some] at names
  obtain ⟨fresh, free⟩ := unused_act d.store
  exact ⟨⟨fresh, free, boundNames_nodup namesOk mem, names, copies⟩, checked⟩

/-- What a call's step binds in the callee's activation, and where its caller
resumes: each name once, each range whole on its base, and each reference parameter and its entry copy one reference that
selects what the parameter may receive where the row ends. -/
theorem rowCallArguments (d : RowDone C P Ty) {entry resume : P} {bindings : List (String × Held)}
    {dests : List Place} (ctl : d.ctl = .call entry bindings dests resume) :
    ∃ k fa cb, d.R.nodeOf resume = some (d.fn, k) ∧ (k ∈ d.node.succ ∨ d.node.back = some k) ∧
      d.R.nodeOf entry = some (fa, 0) ∧ d.R.prog[fa]? = some cb ∧ d.node.evs.any Ev.isTailCall = false ∧
      (bindings.map Prod.fst).Nodup ∧
      (∀ z ∈ bindings, ∀ r : Root, rangeHeldOk (r, z.2) = true) ∧
      ∀ x t, (x, t, BindMode.ref) ∈ cb.params → ∃ v z, (x, v) ∈ bindings ∧ (entryName x, v) ∈ bindings ∧
        v.sel? = some z ∧ argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) cb x t z = true := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨k, fa, e, ws, next, edge, enter, last, callee, _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  obtain ⟨cb, body⟩ := typed_callee (typed_last_event d.reached.1.2.2.2.1 d.body d.atNode last) callee
  obtain ⟨⟨fresh, bind⟩, call⟩ := d.checkedCall ctl last callee body
  have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
  obtain ⟨G, before, prior, _, cut, good, shared, facts, _⟩ := d.sharedBeforeLast last
  have refs : ∀ x t, (x, t, BindMode.ref) ∈ cb.params → ∃ v z, (x, v) ∈ bindings ∧
      (entryName x, v) ∈ bindings ∧ v.sel? = some z ∧
      argPlaced d.R.tc d.store (d.R.rootTy d.st.frames d.store) cb x t z = true ∧
      ∀ r : Root, rangeHeldOk (r, v) = true := by
    intro x t param
    obtain ⟨n, at'⟩ := List.mem_iff_getElem?.mp param
    obtain ⟨v, mem, i, p, rfl, actual, typed, arg, _⟩ := call.atParam bind at'
    obtain ⟨w, one, two, _⟩ := entry_pair bind.names bind.copies param
    have eq := Option.some.inj ((bind.lookup one).symm.trans (bind.lookup mem))
    subst w
    obtain ⟨z, sel, ty⟩ := call.argumentPlaced (d := d) last callee body cut good shared facts actual at' typed arg
    exact ⟨v, z, mem, two, sel, ty⟩
  refine ⟨k, fa, cb, next, edge, enter, body, call_no_tail formed last callee, bind.names.symm ▸ bind.distinct,
    ?_, fun x t param => by
      obtain ⟨v, z, one, two, sel, ty, _⟩ := refs x t param
      exact ⟨v, z, one, two, sel, ty⟩⟩
  rintro ⟨x, v⟩ hz r
  have bound : x ∈ cb.boundNames := by rw [← bind.names]; exact List.mem_map_of_mem hz
  rcases bound_name_cases bound with ⟨t, param⟩ | ⟨y, t, param, name⟩
  · obtain ⟨n, at'⟩ := List.mem_iff_getElem?.mp param
    obtain ⟨w, mem, u, eq, _⟩ := call.atParam bind at'
    have same : v = w := Option.some.inj ((bind.lookup hz).symm.trans (bind.lookup mem))
    show rangeHeldOk (r, v) = true
    rw [same, eq]
    rfl
  · obtain ⟨w, _, one, two, _, _, range⟩ := refs y t param
    have mem : (x, w) ∈ bindings := name.elim (fun eq => eq.symm ▸ one) (fun eq => eq.symm ▸ two)
    have same := Option.some.inj ((bind.lookup hz).symm.trans (bind.lookup mem))
    subst w
    exact range r

/-- Each value a call passes has its key sets live after the call's row, where
each valid reference's were at the boundary before the call's event [PRE-1]. -/
theorem RowDone.argumentKeys (d : RowDone C P Ty) {entry resume : P} {bindings : List (String × Held)}
    {dests : List Place} (ctl : d.ctl = .call entry bindings dests resume)
    (backed : ∀ before prior, d.boundary d.node.evs.dropLast before prior →
      ∀ g ∈ (d.captures d.node.evs.dropLast).input.holders, g.invalid = none →
        ∃ w, RowHolds d.toRowRun g before prior w ∧ selectorRootsLive before w.held = true) :
    ∀ n v, (n, v) ∈ bindings → selectorRootsLive d.store v = true := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨_, fa, e, ws, _, _, _, last, callee, _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  obtain ⟨_, _, _, typed, _⟩ := d.reached.1
  obtain ⟨cb, body⟩ := typed_callee (typed_last_event typed d.body d.atNode last) callee
  obtain ⟨⟨fresh, bind⟩, call⟩ := d.checkedCall ctl last callee body
  obtain ⟨_, before, prior, _, cut, good, _⟩ := d.sharedBeforeLast last
  exact call.passedKeys bind fun i p v t actual ⟨_, param⟩ typed arg =>
    call.argumentKeysLive (d := d) last callee body cut (backed before prior cut)
      good actual param typed arg

omit [Code C P] [DecidableEq Ty] in
/-- A place a call writes through its arguments is one its event names. -/
private theorem called_place {e : Ev Ty} {fa : Nat} {ws : List (RPlace Ty)} {p : RPlace Ty}
    (callee : e.callee = some (fa, ws)) (named : p ∈ ws) : p ∈ e.places := by
  cases e with
  | call _ _ _ _ tail =>
    cases tail with
    | true => simp [Ev.callee] at callee
    | false =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
      obtain ⟨_, rfl⟩ := callee
      exact List.mem_append_left _ named
  | update =>
    simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
    obtain ⟨_, rfl⟩ := callee
    exact List.mem_append_left _ (List.mem_cons_of_mem _ named)
  | _ => simp [Ev.callee] at callee

/-- A reference argument at a parameter its callee's row writes crosses no
measure (`writesMeasure`) and enters no frozen object's value (`writesFrozen`)
[TYPE-2, SHARE-1]. -/
theorem RowDone.passedStorage (d : RowDone C P Ty) {e : Ev Ty} {fa i : Nat} {cb : Body Ty}
    {ws : List (RPlace Ty)} {p : RPlace Ty} {x : String} {t : Ty} {l : Loc Ty}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (arg : (callActuals e)[i]? = some (.ref p))
    (param : cb.params[i + callOffset e]? = some (x, t, .ref)) (written : cb.writesParam x = true)
    (loc : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p) :
    l.throughMeasure = false ∧ l.throughContent = false :=
  ⟨(passes_of_callee callee body).noMeasure_at
    (measuresUnwritten_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state)
      (split_last last))
    arg param written loc,
  (passes_of_callee callee body).noContent_at
    (frozenUnwritten_of_accepted d.reached.1.1 d.body d.atNode (Realized.ins_of_stateAt d.body d.state)
      (split_last last))
    arg param written loc⟩

/-- What a callee writes through an argument lies in storage a write may reach
from the argument's location. -/
theorem RowDone.passedStored (d : RowDone C P Ty) {e : Ev Ty} {fa i : Nat} {cb : Body Ty}
    {ws : List (RPlace Ty)} {p : RPlace Ty} {r : RowEntry} {v : Held} {l : Loc Ty} {q : Place}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (entry : r ∈ cb.row) (writes : r.cat = .writes)
    (row : RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb (callActuals e) (callOffset e) r i p v)
    (loc : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (checks : argLocHolds d.R.tc (d.R.val d.m d.f) d.store d.f.act l (v.targets.getD []) v.base = true)
    (hq : q ∈ heldRowPlaces r.path (some v)) :
    (l.extend (r.path.steps.map RowStep.toStepR)).stored d.R.tc (d.R.val d.m d.f) d.store d.f.act q = true := by
  obtain ⟨_, param, _⟩ := row.param
  have through := d.passedStorage last callee body row.actual param
    (List.any_eq_true.mpr ⟨r, entry, by simp [writes]⟩) loc
  cases ht : v.targets with
  | none =>
    obtain ⟨_, target, _⟩ := heldRowPlaces_target hq
    simp [ht] at target
  | some ts =>
    rw [ht] at checks
    exact FirstEvent.extend_stored ht checks through.1 through.2 (FirstEvent.row_places hq)

/-- What a callee writes through an argument is of no frozen value: the
caller's row covers it, so it lies under a place an entry of that row writes,
in a binding of the caller, or in the state of an object [SHARE-1, EFF-5]. -/
theorem RowDone.calleeWriteUnfrozen (d : RowDone C P Ty) {e : Ev Ty} {fa i : Nat} {cb : Body Ty}
    {ws : List (RPlace Ty)} {p : RPlace Ty} {r : RowEntry} {v : Held} {q : Place}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb) (entry : r ∈ cb.row) (writes : r.cat = .writes)
    (row : RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb (callActuals e) (callOffset e) r i p v)
    (hq : q ∈ heldRowPlaces r.path (some v)) : q.root.isFrozen = false := by
  have sub : e.calledRow d.R.prog = some (substRow cb (callActuals e) (callOffset e), ws) := by
    cases e with
    | call _ _ _ _ tail =>
      cases tail with
      | true => simp [Ev.callee] at callee
      | false =>
        simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
        obtain ⟨rfl, rfl⟩ := callee
        simp [Ev.calledRow, body, callActuals, callOffset]
    | update =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
      obtain ⟨rfl, rfl⟩ := callee
      simp [Ev.calledRow, body, callActuals, callOffset]
    | _ => simp [Ev.callee] at callee
  obtain ⟨ts, l, targets, loc, checks⟩ := row.selection.location
  have stored := d.passedStored last callee body entry writes row loc (by rw [targets]; exact checks) hq
  have written := row.substituted entry
  rw [writes] at written
  have loc' : l.extend (r.path.steps.map RowStep.toStepR) ∈
      resolve (stateBeforeLast d.context d.input d.node.evs) (r.path.subst p) := by
    rw [RowComparison.resolve_row_subst]
    exact List.mem_map_of_mem loc
  obtain ⟨_, _, _, _, _, covered, _⟩ := d.reached.1
  unfold rowsCover at covered
  have check := RowOwners.evs_check _ (Bool.and_eq_true_iff.mp covered).2 d.body d.atNode
    (Realized.ins_of_stateAt d.body d.state) (split_last last)
  simp only [sub, Bool.and_eq_true] at check
  have under : underRow d.context.tc d.context.proves d.b.row true
      (l.extend (r.path.steps.map RowStep.toStepR)) = true :=
    underRow_of_entry (List.all_eq_true.mp (List.all_eq_true.mp check.1.2 _ written) _ loc')
  rcases WriteSource.location_source d.toRowRun under stored
      (fun name _ => (d.comparisonAt d.finalBoundary).2 name) with
    ⟨e', he, cat, w, hw, covers⟩ | ⟨x, _, own⟩ | ⟨x, o, _, inState, _⟩
  · rw [ov_frozen_covers covers]
    exact d.toRowContext.entry_unfrozen he cat hw
  · rw [own]; rfl
  · rw [inState]; rfl

/-- A structural write a call may make through an argument is a proper prefix
of no selection of a holder that survives the call. The call checks REF-2's
question between their locations, and both locations select what the row left
in the store at the boundary before the call. The program may run atomic
statements and start strands. -/
theorem RowDone.calledApart (d : RowDone C P Ty) {e : Ev Ty} {fa i : Nat} {cb : Body Ty}
    {ws : List (RPlace Ty)} {bindings : List (String × Held)} {r : RowEntry} {p : RPlace Ty} {v held : Held}
    {h : Holder Ty} {q : Place} (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb)
    (call : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb bindings (callActuals e) (callOffset e))
    (row : RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb (callActuals e) (callOffset e) r i p v)
    (before : h ∈ (stateBeforeLast d.context d.input d.node.evs).holders) (valid : h.invalid = none)
    (root : d.store.root? (.binding d.f.act h.name) = some held)
    (tests : ∀ l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p, ∀ t ∈ h.targets,
      mayProperPrefixAt d.context (l.extend (r.path.steps.map RowStep.toStepR)) t = false)
    (hq : q ∈ heldRowPlaces r.path (some v)) (nf : q.root.isFrozen = false) :
    (∀ y ∈ held.targets.getD [], machineRel.properPrefix q y = false) ∧ ∀ y ∈ held.base, q.covers y = false := by
  obtain ⟨G, u, prior, _, cut, good, shared, facts, roots⟩ :=
    d.sharedBeforeLast last
  have atBoundary := call.rowBefore (d := d) last callee body cut r i p v row
  obtain ⟨l, hl, y, hy, left⟩ := row.operand call good shared (RowBinding.boundary_ranges cut) atBoundary hq nf
  obtain ⟨z, now, located⟩ := RowComparison.holder good shared before valid
  cases sel : held.sel? with
  | none =>
    cases held with
    | owned => exact ⟨fun _ m => by simp [Held.targets] at m, fun _ m => by simp [Held.base] at m⟩
    | ref => cases sel
    | range => cases sel
  | some z' =>
    have earlier := RowDone.holderBefore (d := d) (root := .binding d.f.act h.name) (y := z')
      last callee cut (by rw [root]; exact sel)
    have eq : z = z' := Option.some.inj (now.symm.trans earlier)
    subst z'
    have same : held.targets.getD [] = z.places ∧ held.base = z.base? := by
      cases held with
      | owned => cases sel
      | ref => cases sel; exact ⟨rfl, rfl⟩
      | range => cases sel; exact ⟨rfl, rfl⟩
    rw [same.1, same.2]
    cases side : z.inFrozen with
    | false =>
      obtain ⟨t, ht, right⟩ := located side
      have apart := RowComparison.noProper_at facts (d.grounded · ·) roots left right (tests l hl t ht)
      exact ⟨fun z hz => ov_unfrozen nf (apart.1 q hy z hz), fun z hz => ov_unfrozen nf (apart.2 q hy z hz)⟩
    | true =>
      have sibs := RowComparison.stored_sibs (RowBinding.boundary_ranges cut) now
      have miss : ∀ y : Place, y.root.isFrozen = true → q.covers y = false := fun y frozen =>
        Bool.eq_false_iff.mpr fun cover => by
          rw [(ov_covers_iff.mp cover).1, nf] at frozen
          cases frozen
      refine ⟨fun y hy => ?_, fun y hy => miss y ?_⟩
      · have ne : (q.root == y.root) = false := beq_eq_false_iff_ne.mpr fun eq => by
          have frozen := (ov_place_frozen sibs hy).trans side
          rw [← eq, nf] at frozen
          cases frozen
        simp [machineRel, ne]
      · cases z with
        | one => cases hy
        | elems b es => cases hy; exact side

/-- `RowCallApart` at the call a row ends with: `calledApart` of the argument
the values passed give. -/
theorem rowCallApart : RowCallApart := by
  intro C P Ty _ _ d e fa off i cb args ws entry bindings dest resume r p v h held c a
    ctl last callee body shape actual bound mem writes _ before _ valid root _ tests q hq
  obtain ⟨rfl, rfl⟩ := callee_actuals shape
  obtain ⟨⟨fresh, bind⟩, call⟩ := d.checkedCall ctl last callee body
  obtain ⟨_, formed, _⟩ := d.reached.1
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
  obtain ⟨i', p', v', row, _, bound'⟩ :=
    call.rowActual (e := r) bind (rowParameter rows (List.mem_of_getElem? body) mem)
  have index : i' = i := by
    have names : (bindings.map Prod.fst).Nodup := bind.names.symm ▸ bind.distinct
    have left : (bindings.map Prod.fst)[i' + callOffset e]? = some r.path.param := by
      rw [List.getElem?_map, bound']
      rfl
    have right : (bindings.map Prod.fst)[i + callOffset e]? = some r.path.param := by
      rw [List.getElem?_map, bound]
      rfl
    have eq := (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp left).1 names).mp
      (left.trans right.symm)
    omega
  subst i'
  have place : p' = p := Arg.ref.inj (Option.some.inj (row.actual.symm.trans actual))
  subst p'
  have value : v' = v := (Prod.mk.inj (Option.some.inj (bound'.symm.trans bound))).2
  subst v'
  exact d.calledApart last callee body call row before valid root tests hq
    (d.calleeWriteUnfrozen last callee body mem writes row hq)

/-- Where a place that a call of the row writes comes from, seen from the store
the row leaves: under what a `writes` entry of `row`, a part of the caller's
row, selects, in a binding of the caller, or, where `opened` holds, in the
state of an object that no reference of the caller's frame named before the
row. -/
def RowRun.WrittenFrom (d : RowRun C P Ty) (row : List RowEntry) (opened : Prop) (q : Place) : Prop :=
  (∃ e ∈ row, e.cat = .writes ∧
    ∃ z ∈ heldRowPlaces e.path (d.store.root? (.binding d.f.act (entryName e.path.param))),
      z.covers q = true) ∨
  (∃ x, q.root = .binding d.f.act x) ∨
  ∃ o, q.root = .state o ∧ opened ∧ ¬ StateHeld.Names d.m.trace d.f o

/-- What a callee writes through an argument is under a place an entry of the
caller's row writes, in a binding of the caller, or in the state of an object.
The write is then reached through a binding of the caller's own statement, and
no such binding selects a state the frame names (`binder_unnamed`): the
statement holds the object (`held`). `row` is the part of the caller's row
that accounts for the write. -/
private theorem RowDone.callWrites (d : RowDone C P Ty) {e : Ev Ty} {fa : Nat}
    {ws : List (RPlace Ty)} {p : RPlace Ty} {l : Loc Ty} {row : List RowEntry} {q : Place} {opened : Prop}
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws)) (named : p ∈ ws)
    (loc : l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) p)
    (under : underRow d.context.tc d.context.proves row true l = true)
    (stored : l.stored d.R.tc (d.R.val d.m d.f) d.store d.f.act q = true)
    (held : ∀ o, q.root = .state o → opened ∨ StateHeld.Names d.m.trace d.f o) :
    d.toRowRun.WrittenFrom row opened q := by
  have refs := (d.comparisonAt d.finalBoundary).2
  rcases WriteSource.location_source d.toRowRun under stored (fun name _ => refs name) with
    ⟨r, inRow, writes, z, hz, cover⟩ | ⟨x', _, own⟩ | ⟨b, o, lroot, state, ks, bound⟩
  · exact .inl ⟨r, inRow, writes, z, by rw [heldRowPlaces_same r.path (refs _)]; exact hz, cover⟩
  · exact .inr (.inl ⟨x', own⟩)
  · have places := called_place callee named
    have binder : b ∈ d.b.atomicBinders :=
      RowKeySets.resolved_state (d := d.toRowContext) (List.dropLast_prefix _)
        (RowOperands.place_not_state d.toRowRun (Ev.mem_of_getLast? last) places)
        (by rw [(d.toRowRun.capturePositions _).2.2.1]; exact loc) b lroot
    have start := WriteSource.binder_start d.toRowRun binder
      (fun z g begins => RowDone.callNoBegin (d := d) last callee _ begins b z g rfl) d.finalBoundary bound
    have unnamed := OpenBelow.binder_unnamed d.reached d.running d.point d.body binder
      ⟨_, _, start, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩
    rcases held o state with opened | named
    · exact .inr (.inr ⟨o, state, opened, unnamed⟩)
    · exact (unnamed named).elim

/-- A structural write a callee may make through its row covers no key set
that a holder surviving the call depends on [PRE-1]. A key set of an argument
of the calling activation is outside it, in no state but one the frame names,
where only the activation's own `writes` entries reach, and those are apart
from the set. The analysis holds
every other one of the holder, and the call tested the write against it
(`survivesEvent`). -/
private theorem RowDone.callKeysApart (d : RowDone C P Ty) {e : Ev Ty} {fa i : Nat} {cb : Body Ty}
    {ws : List (RPlace Ty)} {bindings : List (String × Held)} {r : RowEntry} {p : RPlace Ty} {v held : Held}
    {g : Holder Ty} {q : Place} (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb)
    (call : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb bindings (callActuals e) (callOffset e))
    (row : RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb (callActuals e) (callOffset e) r i p v)
    (named : r.path.subst p ∈ ws) (mem : g ∈ (stateBeforeLast d.context d.input d.node.evs).holders)
    (valid : g.invalid = none) (stored : d.store.root? (.binding d.f.act g.name) = some held)
    (tests : ∀ l ∈ resolve (stateBeforeLast d.context d.input d.node.evs) (r.path.subst p),
      ∀ k ∈ g.supports, mayPrefixOrSelf d.R.tc d.context.proves l k = false)
    (hq : q ∈ heldRowPlaces r.path (some v))
    (source : (∃ e ∈ d.b.row, e.cat = .writes ∧
        ∃ z ∈ heldRowPlaces e.path (d.store.root? (.binding d.f.act (entryName e.path.param))),
          z.covers q = true) ∨
      (∃ x, q.root = .binding d.f.act x) ∨
      ∃ o, q.root = .state o ∧ ¬ StateHeld.Names d.m.trace d.f o) : ∀ y ∈ held.selectors, q.covers y = false := by
  intro y hy
  cases hit : q.covers y with
  | false => rfl
  | true =>
  exfalso
  have root : y.root = q.root := (ov_covers_iff.mp hit).1
  have ref : held.sel? ≠ none := by
    intro none
    cases held with
    | owned => cases hy
    | ref => cases none
    | range => cases none
  obtain ⟨_, u, prior, _, cut, good, _⟩ := d.sharedBeforeLast last
  obtain ⟨G, shared⟩ := d.shared
  have targets := d.sharedAtCut shared.1 cut
  obtain ⟨facts, roots⟩ := d.comparisonAt cut
  have before := RowDone.referenceBefore (d := d) last callee cut stored ref
  have stEq : (d.captures d.node.evs.dropLast).input = stateBeforeLast d.context d.input d.node.evs :=
    (d.toRowRun.capturePositions _).2.2.1
  have here : g ∈ (d.captures d.node.evs.dropLast).input.holders := by
    rw [stEq]
    exact mem
  have events : d.node.evs = d.node.evs.dropLast ++ [e] := split_last last
  have hp : d.node.evs.dropLast <+: d.node.evs := ⟨[e], events.symm⟩
  have inNode : e ∈ d.node.evs := by
    rw [events]
    exact List.mem_append_right _ List.mem_cons_self
  have nf : q.root.isFrozen = false := by
    rcases source with ⟨e', he, cat, z, hz, covers⟩ | ⟨x, own⟩ | ⟨o, state, _⟩
    · rw [KeySetCalls.entries_same d] at hz
      rw [ov_frozen_covers covers]
      exact d.toRowContext.entry_unfrozen he cat hz
    · rw [own]; rfl
    · rw [state]; rfl
  rcases (RowKeySets.boundaries_keyed d.toRowContext shared (RowDone.callNoBegin (d := d) last callee) _ _ _ cut
      g here valid held before).cases hy with frozen | entry | ⟨k, hk, _, w, vals, reads⟩
  · rw [root, nf] at frozen
    cases frozen
  · obtain ⟨outside, rows⟩ := shared.2.2 y entry
    have cover : ∃ e ∈ d.b.row, e.cat = .writes ∧
        ∃ z ∈ heldRowPlaces e.path (d.store.root? (.binding d.f.act (entryName e.path.param))),
          z.covers q = true := by
      rcases source with found | ⟨x, hr⟩ | ⟨o, hr, unnamed⟩
      · exact found
      · simp [outsideAct, root, hr] at outside
      · exfalso
        obtain ⟨x, _, v, found, within⟩ := entry
        obtain ⟨ts, ht⟩ : ∃ ts, v.targets = some ts := by
          cases v with
          | owned => cases within
          | ref => exact ⟨_, rfl⟩
          | range => exact ⟨_, rfl⟩
        obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt d.reached _ _ _ found ht
        exact unnamed (.inl ⟨x.1, k, ts, _, last, .inr ⟨y, within, root.trans hr⟩⟩)
    obtain ⟨e', he, cat, z, hz, covers⟩ := cover
    have sel (s : Store) : (s.root? (.binding d.f.act (entryName e'.path.param))).bind Held.sel? =
        rootSel s d.f.act (.refParam e'.path.param) := by
      simp only [rootSel]
      cases s.root? (.binding d.f.act (entryName e'.path.param)) with
      | none => rfl
      | some v => cases v <;> rfl
    have same : heldRowPlaces e'.path (d.store.root? (.binding d.f.act (entryName e'.path.param))) =
        heldRowPlaces e'.path (d.m.store.root? (.binding d.f.act (entryName e'.path.param))) := by
      unfold heldRowPlaces
      rw [sel, sel, (d.comparisonAt d.finalBoundary).2]
    have miss := rows e' he cat z (same ▸ hz)
    rw [ov_covers_trans covers hit] at miss
    cases miss
  · have atBoundary := call.rowBefore (d := d) last callee body cut r i p v row
    obtain ⟨l, hl, x, hx, left⟩ := row.operand call good targets (Bool.and_eq_true_iff.mp facts.held).2 atBoundary hq nf
    have factsAt : RowComparison.Facts d.R.tc d.context.proves w d.m.store u d.f.act :=
      ⟨facts.cells, facts.held, RowKeyEdits.answers_under d.toRowContext vals, fun _ _ _ _ ha hx hy =>
        RowComparison.compared (RowKeyEdits.comparisons_under d.toRowContext w u (StatesApart.at_boundary d.toRowContext cut)) ha
          (hx.comparedAt roots) (hy.comparedAt roots)⟩
    have place : r.path.subst p ∈ e.places := called_place callee named
    have within : l.extend (r.path.steps.map RowStep.toStepR) ∈
        resolve (stateBeforeLast d.context d.input d.node.evs) (r.path.subst p) := by
      rw [RowComparison.resolve_row_subst]
      exact List.mem_map_of_mem hl
    have plain := SelectorIdentities.resolved (RowKeyEdits.prefix_separate d.toRowRun hp)
      (SelectorIdentities.headName_place (RowKeyEdits.node_named d.toRowRun e inNode) place) _
      (by rw [stEq]; exact within)
    have clear := (RowComparison.compare factsAt (RowKeyEdits.selected_plain plain vals y left)
      (RowComparison.selected (RowKeyEdits.reads_selects (KeySets.reads_iff.mp reads)))).2.1
        (tests _ within k hk)
    have miss := ov_unfrozen nf (clear.1 q hx y (List.mem_singleton_self _))
    rw [hit] at miss
    cases miss

/-- What a call passes to its callee: a key set an argument depends on lies
outside the activation the call begins, and no place a `writes` entry of the
callee's row selects through the arguments covers it. The call compared the
two (`argSetsApart`) [EFF-5, PRE-1]. -/
theorem RowDone.calleeKeysApart (d : RowDone C P Ty) {entry resume : P} {bindings : List (String × Held)}
    {dests : List Place} (ctl : d.ctl = .call entry bindings dests resume) {fa : Nat} {cb : Body Ty}
    (enter : d.R.nodeOf entry = some (fa, 0)) (body : d.R.prog[fa]? = some cb) {act : ActId}
    (fresh : ∀ x v, (Root.binding act x, v) ∉ d.store.roots) (outside : StackOrder.ArgumentsOutside act bindings) :
    entryKeysApart (bindArgs d.store act bindings) cb act := by
  have acts := d.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have ctrl := acts.2
  rw [ctl] at ctrl
  obtain ⟨_, fa', e, ws, _, _, enter', last, callee, _⟩ :=
    callEdge (R := d.R) (m := d.m) (f := d.f) d.atNode ctrl
  have target : fa' = fa := (Prod.mk.inj (Option.some.inj (enter'.symm.trans enter))).1
  subst target
  obtain ⟨⟨_, bound⟩, call⟩ := d.checkedCall ctl last callee body
  have bind : EntryBindings cb d.store act bindings :=
    ⟨fresh, bound.distinct, bound.names, bound.copies⟩
  have sub : e.calledRow d.R.prog = some (substRow cb (callActuals e) (callOffset e), ws) := by
    cases e with
    | call _ _ _ _ tail =>
      cases tail with
      | true => simp [Ev.callee] at callee
      | false =>
        simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
        obtain ⟨rfl, rfl⟩ := callee
        simp [Ev.calledRow, body, callActuals, callOffset]
    | update =>
      simp only [Ev.callee, Option.some.injEq, Prod.mk.injEq] at callee
      obtain ⟨rfl, rfl⟩ := callee
      simp [Ev.calledRow, body, callActuals, callOffset]
    | _ => simp [Ev.callee] at callee
  obtain ⟨_, formed, _⟩ := d.reached.1
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
  obtain ⟨_, u, prior, _, cut, good, _⟩ := d.sharedBeforeLast last
  obtain ⟨G, shared⟩ := d.shared
  have targets := d.sharedAtCut shared.1 cut
  have stEq : (d.captures d.node.evs.dropLast).input = stateBeforeLast d.context d.input d.node.evs :=
    (d.toRowRun.capturePositions _).2.2.1
  rintro q ⟨x, _, held, root, hq⟩
  have mem : (entryName x.1, held) ∈ bindings := by
    rcases bindArgs_roots d.store act bindings _ (ov_root?_mem root) with old | ⟨_, _, hz, eq⟩
    · exact (fresh _ _ old).elim
    · cases eq
      exact hz
  constructor
  · obtain ⟨ts, places⟩ := StateLanding.targets_of_selector hq
    exact List.all_eq_true.mp (outside _ mem ts places).2 q
      (by simp [RefSupport.places, Held.support, hq])
  intro r hr writes p hp
  obtain ⟨i, a, v, row, copy, _⟩ := call.rowActual (e := r) bind (rowParameter rows (List.mem_of_getElem? body) hr)
  rw [copy] at hp
  obtain ⟨l, hl, y, hy, left⟩ := row.operand call good targets (RowBinding.boundary_ranges cut)
    (call.rowBefore (d := d) last callee body cut r i a v row) hp
    (RowDone.calleeWriteUnfrozen (d := d) last callee body hr writes row hp)
  have written := row.substituted hr
  rw [writes] at written
  have within : l.extend (r.path.steps.map RowStep.toStepR) ∈
      resolve (d.captures d.node.evs.dropLast).input (r.path.subst a) := by
    rw [stEq, RowComparison.resolve_row_subst]
    exact List.mem_map_of_mem hl
  have named : entryName x.1 ∈ cb.boundNames := by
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
    obtain ⟨w', hm, j, b, _, actual, typed, arg, _⟩ := call.atParam bind hk
    have same' : w = w' := Option.some.inj ((bind.lookup one).symm.trans (bind.lookup hm))
    rw [same, same'] at hq
    obtain ⟨nd, _⟩ := (call.origin actual typed arg).ready good
    obtain ⟨_, _, found⟩ := call.argumentBefore (d := d) last callee body cut actual (by subst_vars; exact hk) typed arg
    have passed : b ∈ e.refArgs := by
      have member := List.mem_of_getElem? actual
      cases e with
      | call => exact List.mem_filterMap.mpr ⟨_, member, rfl⟩
      | update => exact List.mem_filterMap.mpr ⟨_, member, rfl⟩
      | _ => simp [Ev.callee] at callee
    have events := split_last last
    have clear : ∀ z, EntryKey d.m.store d.b d.f.act z → p.covers z = false := by
      intro z entry
      obtain ⟨ts, l', targets', loc, checks⟩ := row.selection.location
      have stored := d.passedStored last callee body hr writes row loc
        (by rw [targets']; exact checks) hp
      have written' : (i, RowCat.writes, r.path.subst a) ∈ substRow cb (callActuals e) (callOffset e) := written
      have loc' : l'.extend (r.path.steps.map RowStep.toStepR) ∈
          resolve (stateBeforeLast d.context d.input d.node.evs) (r.path.subst a) := by
        rw [RowComparison.resolve_row_subst]
        exact List.mem_map_of_mem loc
      obtain ⟨_, _, _, _, _, covered, recorded, _⟩ := d.reached.1
      unfold rowsCover at covered
      have check := RowOwners.evs_check _ (Bool.and_eq_true_iff.mp covered).2 d.body d.atNode
        (Realized.ins_of_stateAt d.body d.state) events
      simp only [sub, Bool.and_eq_true] at check
      have under : underRow d.context.tc d.context.proves d.b.row true
          (l'.extend (r.path.steps.map RowStep.toStepR)) = true :=
        underRow_of_entry (List.all_eq_true.mp (List.all_eq_true.mp check.1.2 _ written') _ loc')
      have named := writes_of_rows recorded (List.mem_of_getElem? d.body) (List.mem_of_getElem? d.atNode)
        (Ev.mem_of_getLast? last) sub written'
      exact KeySetCalls.entry_missed shared.2.2 (RowDone.callNoBegin (d := d) last callee) under
        (RowKeySets.resolved_state (d := d.toRowContext) (List.dropLast_prefix _)
          (RowOperands.place_not_state d.toRowRun (Ev.mem_of_getLast? last) (called_place callee named))
          (by rw [stEq]; exact loc')) stored entry
    exact KeySetCalls.argument_missed shared (RowDone.callNoBegin (d := d) last callee) events cut
      passed (KeySetCalls.typed_direct typed.referent) nd found.agree found.fresh sub written within left hy
      (RowDone.calleeWriteUnfrozen (d := d) last callee body hr writes row hp) clear (found.keys q hq)

/-- Part 5c4e: the node induction's witnesses, the running frame's map, the
tests at two covers of one identity and the call projection. -/
theorem rowSharingInduction : RowSharingInduction :=
  fun _ _ _ _ _ _ =>
    ⟨RowShares.rowBoundaryWitnesses, RowShares.rowKeepsSharing, RowShares.rowCoversApart, rowCallApart⟩

/-- Whether a place lies outside an activation depends on its root alone. -/
theorem outsideAct_of_root {act : ActId} {p q : Place} (h : p.root = q.root) :
    outsideAct act p = outsideAct act q := by
  unfold outsideAct
  rw [h]

theorem outside_root {act : ActId} {q : Place} (h : outsideAct act q = true) (y : String) :
    q.root ≠ .binding act y := by
  intro eq
  simp [outsideAct, eq] at h

/-- Holes of other roots exempt nothing. -/
private theorem exempt_apart {q : Place} {holes : List Place} (apart : ∀ H ∈ holes, H.root ≠ q.root) :
    exemptUnder q holes = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro H hH
  have outer : q.covers H = false :=
    Bool.eq_false_iff.mpr fun c => apart H hH (ov_covers_iff.mp c).1
  have inner : H.covers q = false :=
    Bool.eq_false_iff.mpr fun c => apart H hH (ov_covers_iff.mp c).1.symm
  simp [outer, inner]

/-- Where no hole covers the place, no exemption is the place itself. -/
private theorem exempt_free {q : Place} {holes : List Place}
    (apart : ∀ H ∈ holes, H.covers q = false) : (exemptUnder q holes).contains [] = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  obtain ⟨H, hH, hf⟩ := List.mem_filterMap.mp (List.contains_iff_mem.mp hc)
  have hq := apart H hH
  simp only [hq, Bool.false_eq_true, ↓reduceIte] at hf
  split at hf
  · rename_i under
    obtain ⟨same, rest, eq⟩ := ov_covers_iff.mp under
    have hd := Option.some.inj hf
    rw [← eq, List.drop_left] at hd
    subst hd
    have self : H = q := by
      obtain ⟨r, p⟩ := H
      obtain ⟨r', p'⟩ := q
      simp only [List.append_nil] at eq
      simp only [Place.mk.injEq]
      exact ⟨same, eq.symm⟩
    rw [self, ov_covers_refl] at hq
    cases hq
  · cases hf

omit [DecidableEq Ty] in
private theorem holdsFitExcept_holes {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    {holes holes' : List Place} (h : exemptUnder q holes = exemptUnder q holes') :
    holdsFitExcept tc s t q holes = holdsFitExcept tc s t q holes' := by
  unfold holdsFitExcept
  rw [h]

omit [DecidableEq Ty] in
/-- A hole neither above nor below the place exempts nothing there. -/
private theorem holdsFitExcept_drop {tc : TypeCells Ty} {s : Store} {t : Ty} {q H : Place}
    {holes : List Place} (outer : q.covers H = false) (inner : H.covers q = false) :
    holdsFitExcept tc s t q (H :: holes) = holdsFitExcept tc s t q holes := by
  apply holdsFitExcept_holes
  simp only [exemptUnder, List.filterMap_cons, outer, inner, Bool.false_eq_true, ↓reduceIte]

omit [DecidableEq Ty] in
private theorem read_fit {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place}
    (h : holdsFitExcept tc s t q [] = true) :
    ∃ w, s.get? q = some (.owned w) ∧ fitsTy tc t w = true := by
  obtain ⟨w, get⟩ := FirstEvent.owned_fit h
  refine ⟨w, get, ?_⟩
  simpa [holdsFitExcept, exemptUnder, get, fitsTy, fitsTyExcept] using h

omit [DecidableEq Ty] in
/-- A place no hole covers holds an owned value where it fits. -/
private theorem read_of_free {tc : TypeCells Ty} {s : Store} {t : Ty} {q : Place} {holes : List Place}
    (h : holdsFitExcept tc s t q holes = true) (free : (exemptUnder q holes).contains [] = false) :
    ∃ w, s.get? q = some (.owned w) := by
  unfold holdsFitExcept at h
  simp only [free, Bool.false_or] at h
  cases hg : s.get? q with
  | none => simp [hg] at h
  | some held => cases held <;> first | exact ⟨_, rfl⟩ | simp [hg] at h

/-- The place of a fitting selection, placed as the selection is: it has the
address of the type it fits, or is a descriptor word. -/
private theorem selFits_member {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty} {holes : List Place}
    {t : Ty} {x : Sel} {q : Place} (fit : selFitsExcept tc s holes t (some x) = true)
    (placed : RowEdit.selectionPlaced tc s rt t x = true) (mem : q ∈ x.places) :
    ∃ a, (RowEdit.addressTy tc s rt q = some a ∨ (a = tc.word ∧ RowEdit.wordPos tc s rt q = true)) ∧
      holdsFitExcept tc s a q holes = true := by
  cases x with
  | one p =>
    have eq : q = p := List.mem_singleton.mp mem
    subst eq
    exact ⟨t, selectionPlaced_one.mp placed, fit⟩
  | elems b es =>
    rw [selectionPlaced_elems] at placed
    obtain ⟨_, a, _, _, he, _, elems⟩ := RowEdit.range_types placed
    simp only [selFitsExcept, he] at fit
    exact ⟨a, .inl (elems q mem), List.all_eq_true.mp fit q mem⟩

/-- The open statement's state is the whole state of an object, and what an
entry of the running frame selects is in no such state: the frame would name
the object (`binder_unnamed`). -/
private theorem RowDone.openApart (d : RowDone C P Ty) {q : Place}
    (opened : d.b.openState d.j d.m.store d.f.act = some q) :
    q.path = [] ∧ ∀ E ∈ rowHoles d.m.store d.b d.f.act [], E.root ≠ q.root := by
  obtain ⟨x, opens, bound⟩ := Option.bind_eq_some_iff.mp opened
  obtain ⟨o, rfl, saved⟩ := OpenStateRootTyped.boundState_eq bound
  have label := OpenStateRootTyped.label_of_open opens
  have binder := BinderSet.label_binder d.j (Pr.label_lt label) x label
  refine ⟨rfl, fun E hole root => ?_⟩
  simp only [rowHoles, List.nil_append, List.mem_flatMap] at hole
  obtain ⟨⟨y, t, mode⟩, _, here⟩ := hole
  dsimp only at here
  split at here
  · exact OpenBelow.binder_unnamed d.reached d.running d.point d.body binder
      ⟨_, _, saved, rfl, .inl (.inl ⟨_, List.mem_singleton_self _, rfl⟩)⟩ (d.entryNames here root)
  · cases here

/-- A place that covers a whole root is that root. -/
private theorem whole_covered {q E : Place} (whole : E.path = []) (cover : q.covers E = true) : E = q := by
  obtain ⟨same, l, path⟩ := ov_covers_iff.mp cover
  rw [whole] at path
  have none := (List.append_eq_nil_iff.mp path).1
  exact covers_antisymm (ov_covers_iff.mpr ⟨same.symm, [], by simp [whole, none]⟩) cover

/-- A reached entry target holds a value of the shape its parameter's type
gives, placed so, where the row ends, but at the places its control writes
later: the row's own agreement gives both. The state of the open statement
does the same with the type of the statement's binding (`openStateFit`,
`OpenStateRootTyped`). -/
private theorem RowDone.entryTargetAt (d : RowDone C P Ty)
    {E : Place} (hole : E ∈ rowEntryTargets d.m.store d.b d.f.act d.j) :
    ∃ t, placeTyped d.R.tc d.store (d.R.rootTy d.st.frames d.store) t E = true ∧
      holdsFitExcept d.R.tc d.store t E d.ctl.pendingDest = true := by
  rcases List.mem_append.mp hole with hole | hole
  rotate_left
  · have opened : d.b.openState d.j d.m.store d.f.act = some E := by simpa using hole
    obtain ⟨x, opens, bound⟩ := Option.bind_eq_some_iff.mp opened
    have label := OpenStateRootTyped.label_of_open opens
    have binder := BinderSet.label_binder d.j (Pr.label_lt label) x label
    obtain ⟨t, decl⟩ := Guards.binder_ref d.reached.1.2.2.2.1 d.body binder
    have typed := openStateRootTyped C P Ty d x t E opens decl bound
    have fit := d.open_state d.reached
    unfold openStateFit at fit
    simp only [RowRun.context, ctxAt, opens, decl, bound] at fit
    refine ⟨t, placeTyped_of_typed ?_, holdsFit_mono (fun z hz => ?_) fit⟩
    · obtain ⟨o, rfl, _⟩ := OpenStateRootTyped.boundState_eq bound
      have typed : d.R.rootTy d.st.frames d.store (.state o) = some t := typed
      simp [typedAt, typeUnder, Place.covers, typed]
    · split at hz
      · rename_i control
        rw [control]
        exact RowShape.mem_of_guard hz
      · rename_i control
        rw [control]
        exact RowShape.mem_of_guard hz
      · cases hz
  obtain ⟨t, fit, placed⟩ := RowHeldFit.entry_target d rowEntriesTyped hole
  exact ⟨t, placed, fit⟩

/-- A placed position depends on the store only at its root. -/
private theorem placed_root {tc : TypeCells Ty} {s u : Store} {rt : Root → Option Ty} {t : Ty} {q : Place}
    (same : u.root? q.root = s.root? q.root) : placeTyped tc u rt t q = placeTyped tc s rt t q := by
  unfold placeTyped
  rw [CallFill.typed_root same, wordTyped_congr rfl (StateProof.get?_of_same_root (⟨q.root, []⟩ : Place) same)]

/-- A reached entry target outside the activation, or the state of the open
statement, holds a value of its type's shape, placed so, in any store that
keeps its root and the root types as the row leaves them, where the pending
destinations of the step lie in the activation. -/
theorem RowDone.entryTarget (d : RowDone C P Ty)
    (dests : ∀ t ∈ d.ctl.pendingDest, outsideAct d.f.act t = false)
    {E : Place} (hole : E ∈ rowEntryTargets d.m.store d.b d.f.act d.j) (outside : outsideAct d.f.act E = true)
    {s : Store} (types : d.R.rootTy d.st.frames d.store = d.R.rootTy d.st.frames s)
    (same : d.store.root? E.root = s.root? E.root) :
    ∃ t, placeTyped d.R.tc s (d.R.rootTy d.st.frames s) t E = true ∧
      holdsFitExcept d.R.tc s t E [] = true := by
  obtain ⟨t, typed, fit⟩ := d.entryTargetAt hole
  have apart : ∀ H ∈ d.ctl.pendingDest, H.root ≠ E.root := fun H hH eq => by
    have inside := dests H hH
    rw [outsideAct_of_root eq, outside] at inside
    cases inside
  have noDest : holdsFitExcept d.R.tc d.store t E d.ctl.pendingDest = holdsFitExcept d.R.tc d.store t E [] :=
    holdsFitExcept_holes (by rw [exempt_apart apart]; rfl)
  rw [← types]
  exact ⟨t, (placed_root same.symm).trans typed,
    (holdsFitExcept_same (StateProof.get?_of_same_root _ same.symm)).trans (noDest.symm.trans fit)⟩

/-- What a valid holder gives at an event boundary, from its selection and
occupancy there (`RowBoundarySelected`), as a call that passes it asks
(`PassedReady`). A place in the activation exists and is filled.
A place under a reached entry target fits as that target does there
(`entries`), and so does one under the state of the open statement. A place
under none fits but at these targets and
the saved results strictly inside it, each of which holds a fitting value
in its position: such a target is among its storage's filled
slots by `RowBoundarySelected`'s inner clause, and a saved result outside
the activation lies under a reached entry target (`dests`). A named
constant needs only its read. A descriptor word fits as the storage it is a
word of does, or as the entry target it is; no place lies under it. -/
theorem RowDone.holderReady (d : RowDone C P Ty)
    (selected : RowBoundarySelected) {pre : List (Ev Ty)}
    {before : Store} {prior : List RowEvent} (cut : d.boundary pre before prior)
    (law : LawfulCells d.R.tc) (ranges : rangesWellFormed before = true)
    (waits : d.ctl.waitingBinder d.node = none)
    (entries : ∀ E ∈ rowEntryTargets d.m.store d.b d.f.act d.j, outsideAct d.f.act E = true →
      ∃ t, placeTyped d.R.tc before (d.R.rootTy d.st.frames before) t E = true ∧
        holdsFitExcept d.R.tc before t E [] = true)
    (dests : ∀ H ∈ d.ctl.pendingDest, outsideAct d.f.act H = true →
      (∃ E ∈ rowEntryTargets d.m.store d.b d.f.act d.j, E.covers H = true) ∧
      ∃ t w, pendingPosition d.R.tc before (d.R.rootTy d.st.frames before) t H = true ∧
        before.get? H = some (.owned w) ∧ fitsTy d.R.tc t w = true)
    {g : Holder Ty} (mem' : g ∈ (d.captures pre).input.holders) (valid : g.invalid = none) {x : Sel}
    (lookup : (before.root? (.binding d.f.act g.name)).bind Held.sel? = some x)
    (out : x.inFrozen = false) : ∀ q ∈ x.places,
      (∀ u, RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some u →
        if outsideAct d.f.act q && !q.root.isConstant then holdsFitExcept d.R.tc before u q [] = true
        else before.placeExists q = true ∧ (before.holds q = true ∨
          slotFilled d.R.tc before (d.R.rootTy d.st.frames before) q = true)) ∧
      (RowEdit.wordPos d.R.tc before (d.R.rootTy d.st.frames before) q = true →
        before.placeExists q = true ∧ (outsideAct d.f.act q = true → q.root.isConstant = false →
          holdsFitExcept d.R.tc before d.R.tc.word q [] = true)) := by
  intro q target
  obtain ⟨w, sel, occ, nested, _⟩ := (selected C P Ty d _ _ _ cut).2 g mem' valid
  rw [sel.root, Option.bind_some] at lookup
  have places : w.targets = x.places := by
    have hp := sel.places
    cases hw : w.held with
    | owned _ => simp [hw, Held.sel?] at lookup
    | ref p =>
      simp only [hw, Held.sel?, Option.some.injEq] at lookup
      simp only [hw, Held.targets, Option.some.injEq] at hp
      rw [← hp, ← lookup]
      rfl
    | range b es =>
      simp only [hw, Held.sel?, Option.some.injEq] at lookup
      simp only [hw, Held.targets, Option.some.injEq] at hp
      rw [← hp, ← lookup]
      rfl
  have qw : q ∈ w.targets := by
    rw [places]
    exact target
  have present := List.all_eq_true.mp sel.existsAt q qw
  obtain ⟨_, path, _⟩ := cut.2.2
  have bound := path.boundAt (FrameStep.inv_reaches d.running.1 (FrameStep.inv_start d.R.code)).bound
  -- a selected place in an older activation fits but at the selection's holes
  have outer (hout : outsideAct d.f.act q = true) : ∃ a,
      (RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some a ∨
        (a = d.R.tc.word ∧ RowEdit.wordPos d.R.tc before (d.R.rootTy d.st.frames before) q = true)) ∧
      holdsFitExcept d.R.tc before a q (selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl g.name) = true := by
    have allOut : (w.targets.all (outsideAct d.f.act) && w.held.base.all (fun b => outsideAct d.f.act b.toPlace)) = true := by
      have hp := sel.places
      have root := sel.root
      cases hw : w.held with
      | owned _ => simp [hw, Held.targets] at hp
      | ref p =>
        simp only [hw, Held.targets, Option.some.injEq] at hp
        rw [← hp] at qw ⊢
        have qp : q = p := List.mem_singleton.mp qw
        subst qp
        simp [Held.base, hout]
      | range b es =>
        simp only [hw, Held.targets, Option.some.injEq] at hp
        rw [hw] at root
        rw [← hp] at qw ⊢
        obtain ⟨slots, _⟩ := ov_root_range ranges root
        have rootOf (p : Place) (hp : p ∈ es) : p.root = b.root := by
          obtain ⟨k, rfl⟩ := slots p hp
          rfl
        have outOf (p : Place) (hp : p.root = b.root) : outsideAct d.f.act p = true := by
          rw [outsideAct_of_root (hp.trans (rootOf q qw).symm), hout]
        simp only [Held.base, Option.all_some, Bool.and_eq_true, List.all_eq_true]
        exact ⟨fun p hp => outOf p (rootOf p hp), outOf b rfl⟩
    have fits := sel.fits allOut
    have into : w.held.intoFrozen = false := by
      rw [← out]
      generalize w.held = held at lookup
      cases held <;> simp [Held.sel?] at lookup <;> subst x <;> rfl
    obtain ⟨t, y, decl, selected, placed⟩ := qualified_placed (sel.selected into).2.1
    obtain rfl : x = y := Option.some.inj (lookup.symm.trans selected)
    unfold heldFits at fits
    simp only [decl, lookup] at fits
    exact selFits_member (Bool.and_eq_true_iff.mp fits).1 placed target
  have holeOf (H : Place) (hH : H ∈ selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl g.name) :
      H ∈ d.ctl.pendingDest ∨ H ∈ rowEntryTargets d.m.store d.b d.f.act d.j := by
    simp only [selectionHoles, waits, referentHoles, rowHoles, List.mem_append] at hH
    simp only [rowEntryTargets, rowHoles, List.nil_append, List.mem_append]
    rcases hH with (hd | he) | ho
    · exact .inl hd
    · exact .inr (.inl he)
    · exact .inr (.inr ho)
  have apartAll (hout : outsideAct d.f.act q = true)
      (cov : ¬ ∃ E ∈ rowEntryTargets d.m.store d.b d.f.act d.j, E.covers q = true)
      (H : Place) (hH : H ∈ selectionHoles d.m.store d.b d.f.act d.j d.node d.ctl g.name) :
      H.covers q = false := by
    rcases holeOf H hH with hd | he
    · refine Bool.eq_false_iff.mpr fun c => ?_
      obtain ⟨⟨E, hE, cE⟩, _⟩ := dests H hd ((outsideAct_of_root (ov_covers_iff.mp c).1.symm).trans hout)
      exact cov ⟨E, hE, ov_covers_trans cE c⟩
    · exact Bool.eq_false_iff.mpr fun c => cov ⟨H, he, c⟩
  refine ⟨fun u addr => ?_, fun word => ⟨present, fun hout const => ?_⟩⟩
  · cases hout : outsideAct d.f.act q with
    | false =>
      rw [ite_eq_right (by simp)]
      exact ⟨present, .inr (occ q qw (.inl hout))⟩
    | true =>
      obtain ⟨a, place, fitq⟩ := outer hout
      have addrq : RowEdit.addressTy d.R.tc before (d.R.rootTy d.st.frames before) q = some a := by
        rcases place with addrq | ⟨_, word⟩
        · exact addrq
        · rw [RowEdit.wordPos_untyped word] at addr
          cases addr
      obtain rfl : u = a := Option.some.inj (addr.symm.trans addrq)
      by_cases cov : ∃ E ∈ rowEntryTargets d.m.store d.b d.f.act d.j, E.covers q = true
      · obtain ⟨E, hole, cover⟩ := cov
        have rootE : q.root = E.root := (ov_covers_iff.mp cover).1
        have outE : outsideAct d.f.act E = true := (outsideAct_of_root rootE).symm.trans hout
        obtain ⟨tE, typedE, fitE⟩ := entries E hole outE
        have heldE := holds_of_holdsFitExcept_nil fitE
        have last : before.holds q = true ∨
            slotFilled d.R.tc before (d.R.rootTy d.st.frames before) q = true := by
          by_cases eq : E = q
          · subst eq
            exact .inl heldE
          · exact .inr (occ q qw (.inr ⟨E, hole, cover, eq⟩))
        cases const : q.root.isConstant with
        | true =>
          rw [ite_eq_right (by simp)]
          exact ⟨present, last⟩
        | false =>
          rw [ite_eq_left (by simp)]
          have addrE := RowHeldFit.address_of_placed
            (fun c eq => by rw [rootE, eq] at const; simp [Root.isConstant] at const) typedE addr cover
          have full := TargetAt.of_fit bound addrE fitE
          exact (full.follow law addrE cover addr (slotsReady_of_exists present last)).1.fits
      · have apart := apartAll hout cov
        obtain ⟨v, get⟩ := read_of_free fitq (exempt_free apart)
        cases const : q.root.isConstant with
        | true =>
          rw [ite_eq_right (by simp)]
          exact ⟨present, .inl (by simp [Store.holds, get])⟩
        | false =>
          rw [ite_eq_left (by simp)]
          have ncq : ∀ c, q.root ≠ .constant c := fun c eq => by
            rw [eq] at const
            simp [Root.isConstant] at const
          -- each hole lies inside, where it holds a fitting value in its position
          refine RowHeldFit.restore (H := []) law ?_ ?_ (fun _ h => nomatch h) (fun _ h => h) apart fitq addr
          · intro H hH inner _ _ t addrH
            have rootH : H.root = q.root := (ov_covers_iff.mp inner).1
            have ncH : ∀ c, H.root ≠ .constant c := fun c eq => ncq c (rootH.symm.trans eq)
            have outH : outsideAct d.f.act H = true := (outsideAct_of_root rootH).trans hout
            rcases holeOf H hH with hd | hole
            · obtain ⟨_, tH, wH, pos, getH, fitsH⟩ := dests H hd outH
              have pos := Bool.and_eq_true_iff.mp pos
              obtain rfl : t = tH := Option.some.inj (addrH.symm.trans (CallFill.address_of_typed ncH (RowEdit.address_some rfl addrH) pos.1))
              exact ⟨by simpa [holdsFitExcept, exemptUnder, getH, fitsTy, fitsTyExcept] using fitsH,
                (Bool.and_eq_true_iff.mp pos.2).1⟩
            · obtain ⟨tH, typedH, fitH⟩ := entries H hole outH
              obtain rfl : t = tH := Option.some.inj (addrH.symm.trans
                (RowHeldFit.address_of_placed ncH typedH addrH (ov_covers_refl _)))
              refine ⟨fitH, nested q qw hout H hole inner fun eq => ?_⟩
              have away := apart H hH
              rw [eq, ov_covers_refl] at away
              cases away
          · intro H hH c t cover eq addrC _
            cases el : d.R.tc.elem t with
            | none => rfl
            | some e =>
              exfalso
              have untyped := RowHeldFit.slots_untyped addrC el
              rw [← eq] at untyped
              have rootH : H.root = q.root := by
                rw [eq]
                exact (ov_covers_iff.mp cover).1
              have ncH : ∀ c, H.root ≠ .constant c := fun c eq => ncq c (rootH.symm.trans eq)
              have outH : outsideAct d.f.act H = true := (outsideAct_of_root rootH).trans hout
              have absent {tH : Ty} (typed : typedAt d.R.tc before (d.R.rootTy d.st.frames before) tH H = true) :
                  False := by
                rw [CallFill.address_of_typed ncH (RowEdit.address_some rootH addr) typed] at untyped
                cases untyped
              rcases holeOf H hH with hd | hole
              · obtain ⟨_, _, _, pos, _⟩ := dests H hd outH
                exact absent (Bool.and_eq_true_iff.mp pos).1
              · obtain ⟨_, typedH, _⟩ := entries H hole outH
                rcases Bool.or_eq_true_iff.mp typedH with typed | isWord
                · exact absent typed
                · exact RowHeldFit.word_slots ncH eq addrC el isWord
  · obtain ⟨a, place, fitq⟩ := outer hout
    obtain rfl : a = d.R.tc.word := by
      rcases place with addr | ⟨eq, _⟩
      · rw [RowEdit.wordPos_untyped word] at addr
        cases addr
      · exact eq
    have ncq : ∀ c, q.root ≠ .constant c := fun c eq => by
      rw [eq] at const
      simp [Root.isConstant] at const
    by_cases cov : ∃ E ∈ rowEntryTargets d.m.store d.b d.f.act d.j, E.covers q = true
    · obtain ⟨E, hole, cover⟩ := cov
      have rootE : q.root = E.root := (ov_covers_iff.mp cover).1
      obtain ⟨tE, typedE, fitE⟩ := entries E hole ((outsideAct_of_root rootE).symm.trans hout)
      obtain ⟨z, ws, T, rfl, path, addrZ⟩ := wordPos_iff.mp word
      have ncE : ∀ c, E.root ≠ .constant c := fun c eq => ncq c (rootE.trans eq)
      rcases RowEdit.word_over path addrZ (RowHeldFit.placed_position ncE (RowEdit.address_some (q := z) rootE.symm addrZ) typedE) cover with over | same
      · have addrE := RowHeldFit.address_of_placed ncE typedE addrZ over
        have full := TargetAt.of_fit bound addrE fitE
        exact RowHeldFit.word_fit law path
          (full.follow law addrE over addrZ (slotsReady_parent (wordPath_ne path) present)).1.fits
      · subst same
        rcases Bool.or_eq_true_iff.mp typedE with typed | isWord
        · have addrE := CallFill.address_of_typed ncq (RowEdit.address_some (q := z) rfl addrZ) typed
          rw [RowEdit.wordPos_untyped word] at addrE
          cases addrE
        · rw [wordTyped_ty isWord] at fitE
          exact fitE
    · exact RowHeldFit.word_fit_any law [] fitq (exempt_free (apartAll hout cov))

/-- What the holders a call passes give at the boundary before its event
(`PassedReady`). -/
theorem RowDone.passedReady (d : RowDone C P Ty)
    (selected : RowBoundarySelected) {e : Ev Ty} {G : TargetMap}
    {before : Store} {prior : List RowEvent} (cut : d.boundary d.node.evs.dropLast before prior)
    (facts : RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store before d.f.act)
    {entry resume : P} {args : List (String × Held)} {saved : List Place}
    (ctl : d.ctl = .call entry args saved resume)
    (entries : ∀ E ∈ rowEntryTargets d.m.store d.b d.f.act d.j, outsideAct d.f.act E = true →
      ∃ t, placeTyped d.R.tc before (d.R.rootTy d.st.frames before) t E = true ∧
        holdsFitExcept d.R.tc before t E [] = true)
    (dests : ∀ H ∈ d.ctl.pendingDest, outsideAct d.f.act H = true →
      (∃ E ∈ rowEntryTargets d.m.store d.b d.f.act d.j, E.covers H = true) ∧
      ∃ t w, pendingPosition d.R.tc before (d.R.rootTy d.st.frames before) t H = true ∧
        before.get? H = some (.owned w) ∧ fitsTy d.R.tc t w = true) :
    PassedReady d.toRowContext e before G := by
  unfold PassedReady
  intro g _ _ mem valid _ _ _ x lookup out
  exact fun _ => d.holderReady selected cut facts.cells facts.ranges (by simp [ctl, Control.waitingBinder]) entries dests
    (by rw [(d.toRowRun.capturePositions _).2.2.1]; exact mem) valid lookup out

/-- A place a `writes` entry selects below its parameter's entry target
covers a reached entry target only where the target also covers it: two
parameters' entries are apart where one writes (`rowsApartHeld`), and the
slots of one range are distinct places of the same depth. -/
private theorem RowDone.writeCoversEntry (d : RowDone C P Ty) {e : RowEntry}
    (he : e ∈ d.b.row) (hw : e.cat = .writes) {z : Place}
    (hz : z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))))
    {E : Place} (hole : E ∈ rowHoles d.m.store d.b d.f.act []) (cover : z.covers E = true) :
    E.covers z = true := by
  have nf : z.root.isFrozen = false := d.toRowContext.entry_unfrozen he hw hz
  have ag := d.agrees
  simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at ag
  have apart := ag.1.2.1.1
  have ranges := ag.1.2.2.2
  have back (len : z.path.length = E.path.length) : E.covers z = true := by
    obtain ⟨same, tail, eq⟩ := ov_covers_iff.mp cover
    have l := congrArg List.length eq
    simp only [List.length_append] at l
    have nil : tail = [] := List.length_eq_zero_iff.mp (by omega)
    subst nil
    exact ov_covers_iff.mpr ⟨same.symm, [], by simpa using eq.symm⟩
  simp only [rowHoles, List.nil_append, List.mem_flatMap] at hole
  obtain ⟨⟨x, t, mode⟩, _, here⟩ := hole
  dsimp only at here
  have found : (mode == .ref && d.b.inRow x) = true ∧
      E ∈ heldTargets d.m.store (.binding d.f.act (entryName x)) := by
    split at here
    · rename_i reached
      exact ⟨reached, here⟩
    · cases here
  obtain ⟨reached, here⟩ := found
  obtain ⟨_, inRow⟩ := Bool.and_eq_true_iff.mp reached
  unfold heldTargets at here
  cases hr : d.m.store.root? (.binding d.f.act (entryName x)) with
  | none => simp [hr] at here
  | some v =>
    rw [hr] at here
    simp only [Option.bind_some] at here
    by_cases same : x = e.path.param
    · rw [← same, hr] at hz
      cases v with
      | owned => simp [Held.targets] at here
      | ref q =>
        simp only [Held.targets, Option.getD_some, List.mem_singleton] at here
        subst here
        rw [heldRowPlaces_ref, List.mem_singleton] at hz
        subst hz
        exact ov_covers_below _ _
      | range b es =>
        simp only [Held.targets, Option.getD_some] at here
        rw [heldRowPlaces_range] at hz
        have hz' : z ∈ es := by
          split at hz
          · exact hz
          · cases hz
        obtain ⟨slots, _⟩ := ov_root_range ranges hr
        obtain ⟨k, rfl⟩ := slots z hz'
        obtain ⟨k', rfl⟩ := slots E here
        exact back (by simp [Place.below])
    · obtain ⟨e', he', px⟩ := List.any_eq_true.mp inRow
      have px' : e'.path.param = x := beq_iff_eq.mp px
      simp only [rowsApartHeld] at apart
      have h1 := List.all_eq_true.mp apart e he
      simp only [hw, bne_self_eq_false, Bool.false_or] at h1
      have h2 := List.all_eq_true.mp h1 e' he'
      have ne : (e'.path.param == e.path.param) = false := by
        rw [px']
        exact beq_false_of_ne same
      simp only [ne, Bool.false_or] at h2
      have h3 := List.all_eq_true.mp h2 z hz
      rw [px', hr] at h3
      cases v with
      | owned => simp [Held.targets] at here
      | ref q ks =>
        simp only [Held.targets, Option.getD_some, List.mem_singleton] at here
        subst here
        have ok : rowApartFrom z (some (.ref E ks)) e'.path =
            (heldRowPlaces e'.path (some (.ref E ks))).all fun w => !z.overlaps w := by
          unfold rowApartFrom
          rw [nf, Bool.false_or]
        rw [ok, heldRowPlaces_ref] at h3
        have h4 := List.all_eq_true.mp h3 _ List.mem_cons_self
        rw [overlaps_of_covers (ov_covers_trans cover (ov_covers_below _ _)) (ov_covers_refl _)] at h4
        simp at h4
      | range b es ks =>
        simp only [Held.targets, Option.getD_some] at here
        cases hs : e'.path.steps with
        | nil =>
          have ok : rowApartFrom z (some (.range b es ks)) e'.path = es.all fun w => !z.overlaps w := by
            unfold rowApartFrom
            simp [nf, hs, heldRowPlaces_range]
          rw [ok] at h3
          have h4 := List.all_eq_true.mp h3 E here
          rw [overlaps_of_covers cover (ov_covers_refl _)] at h4
          simp at h4
        | cons step steps =>
          have ok : rowApartFrom z (some (.range b es ks)) e'.path =
              es.all fun w => !machineRel.properPrefix z w := by
            unfold rowApartFrom
            rw [nf, Bool.false_or, hs]
          rw [ok] at h3
          have h4 := List.all_eq_true.mp h3 E here
          by_cases len : z.path.length = E.path.length
          · exact back len
          · obtain ⟨rootEq, tail, eq⟩ := ov_covers_iff.mp cover
            have l := congrArg List.length eq
            simp only [List.length_append] at l
            have lt : z.path.length < E.path.length := by
              cases tail with
              | nil => simp at l; omega
              | cons _ _ => simp at l; omega
            have pp : machineRel.properPrefix z E = true := by
              simp only [machineRel, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
                List.isPrefixOf_iff_prefix]
              exact ⟨⟨rootEq.symm, lt⟩, ⟨tail, eq⟩⟩
            rw [pp] at h4
            simp at h4

/-- At an update, a reached entry target outside the activation, or the state
of the open statement, fits in the store before the update's event. The row leaves it fitting but at the
saved destination. A destination that does not contain it is filled back
with the old value the update read. One that contains it is the target
itself, and the old value fits there: a written place covers no other
reached entry target (`writeCoversEntry`), the open statement's state holds
none (`openApart`), and nothing contains a whole state but itself. -/
theorem RowDone.entryTargetUpdate (d : RowDone C P Ty)
    {dest : Place} {ty : Ty} {old : Owned} {mid before : Store}
    {take : Bool} (types : d.R.rootTy d.st.frames d.store = d.R.rootTy d.st.frames before)
    (pending : d.ctl.pendingDest = [dest])
    (read : UpdateRead d.R.tc (d.R.rootTy d.st.frames before) before mid d.store dest ty old take)
    (sameT : ∀ r, (∀ y, r ≠ .binding d.f.act y) → d.store.root? r = mid.root? r)
    (fit : fitsTy d.R.tc ty old = true)
    (posT : pendingPosition d.R.tc mid (d.R.rootTy d.st.frames before) ty dest = true)
    (posB : pendingPosition d.R.tc before (d.R.rootTy d.st.frames before) ty dest = true)
    (nc : ∀ c, dest.root ≠ .constant c)
    (written : outsideAct d.f.act dest = true → (∃ e ∈ d.b.row, e.cat = .writes ∧
      ∃ z ∈ heldRowPlaces e.path (d.m.store.root? (.binding d.f.act (entryName e.path.param))),
        z.covers dest = true) ∨ d.b.openState d.j d.m.store d.f.act = some ⟨dest.root, []⟩)
    {E : Place} (hole : E ∈ rowEntryTargets d.m.store d.b d.f.act d.j) (outside : outsideAct d.f.act E = true) :
    ∃ tE, placeTyped d.R.tc before (d.R.rootTy d.st.frames before) tE E = true ∧
      holdsFitExcept d.R.tc before tE E [] = true := by
  obtain ⟨tE, typedD, fitD⟩ := d.entryTargetAt hole
  rw [types] at typedD
  rw [pending] at fitD
  have rootsE := sameT E.root (outside_root outside)
  have placedT : placeTyped d.R.tc mid (d.R.rootTy d.st.frames before) tE E = true :=
    (placed_root rootsE).symm.trans typedD
  have fitT : holdsFitExcept d.R.tc mid tE E [dest] = true :=
    (holdsFitExcept_same (StateProof.get?_of_same_root _ rootsE)).symm.trans fitD
  have typedDest := (Bool.and_eq_true_iff.mp posT).1
  have top := RowEdit.typedAt_some nc (pending_unfrozen posT) typedDest
  have only (under : dest.covers E = true) : E = dest := by
    by_cases eq : E = dest
    · exact eq
    exfalso
    have rootED : E.root = dest.root := (ov_covers_iff.mp under).1
    rcases List.mem_append.mp hole with entry | state
    · rcases written ((outsideAct_of_root rootED).symm.trans outside) with ⟨e, he, hw, z, hz, cz⟩ | opened
      · have back := d.writeCoversEntry he hw hz entry (ov_covers_trans cz under)
        exact eq (covers_antisymm (ov_covers_trans back cz) under)
      · exact (d.openApart opened).2 E entry rootED
    · exact eq (whole_covered (d.openApart (by simpa using state)).1 under)
  rcases Bool.or_eq_true_iff.mp placedT with typedT | isWord
  rotate_left
  · -- a descriptor word lies apart from the destination, which has an address
    have addrDest := CallFill.address_of_typed nc top typedDest
    have outer : E.covers dest = false := by
      refine Bool.eq_false_iff.mpr fun cover => ?_
      have ncE : ∀ c, E.root ≠ .constant c := fun c eq => nc c ((ov_covers_iff.mp cover).1.trans eq)
      rw [RowHeldFit.word_covers_none (RowHeldFit.wordPos_of_typed ncE isWord) addrDest] at cover
      cases cover
    have inner : dest.covers E = false := Bool.eq_false_iff.mpr fun cover => by
      rw [only cover, ov_covers_refl] at outer
      cases outer
    rw [holdsFitExcept_drop outer inner] at fitT
    rcases read.first with ⟨_, put, _⟩ | ⟨_, rfl⟩
    · obtain ⟨u, hu, _, reads⟩ := CallReplay.restoreTake read.read put
      have same : u.root? E.root = before.root? E.root := reads ⟨E.root, []⟩
      have wordU := RowKept.Edit.word (.inr ⟨_, hu⟩)
        (RowKept.protect fun c => by rw [inner] at c; cases c) isWord
      refine ⟨tE, (placed_root same).symm.trans (placeTyped_of_word wordU),
        (holdsFitExcept_same (StateProof.get?_of_same_root _ same)).symm.trans ?_⟩
      simpa only [holdsFitExcept, StateProof.get?_put_apart hu
        (show dest.overlaps E = false by simp [Place.overlaps, inner, outer])] using fitT
    · exact ⟨tE, placedT, fitT⟩
  by_cases under : dest.covers E = true
  · rw [only under] at typedT ⊢
    have same := (CallFill.address_of_typed nc top typedDest).symm.trans (CallFill.address_of_typed nc top typedT)
    obtain rfl : ty = tE := Option.some.inj same
    refine ⟨ty, placeTyped_of_typed (Bool.and_eq_true_iff.mp posB).1, ?_⟩
    simpa [holdsFitExcept, exemptUnder, read.read, fitsTy, fitsTyExcept] using fit
  · obtain ⟨u, edit, roots⟩ : ∃ u, RowKept.Edit mid u dest ∧ ∀ r, u.root? r = before.root? r := by
      rcases read.first with ⟨_, put, _⟩ | ⟨_, rfl⟩
      · obtain ⟨u, hu, _, reads⟩ := CallReplay.restoreTake read.read put
        exact ⟨u, .inr ⟨_, hu⟩, fun r => reads ⟨r, []⟩⟩
      · exact ⟨mid, .inl rfl, fun _ => rfl⟩
    have value : u.get? dest = some (.owned old) :=
      (StateProof.get?_of_same_root dest (roots dest.root)).trans read.read
    have filled := CallFill.fill (holes := []) edit nc posT value fit typedT
      (fun cover _ => CallFill.address_of_typed (fun c h => nc c ((ov_covers_iff.mp cover).1.trans h))
        (by rw [← (ov_covers_iff.mp cover).1]; exact top) typedT)
      (fun c => absurd c under) fitT
    have typedU := edit.typed (RowKept.protect (fun c => absurd c under)) typedT
    exact ⟨tE, placeTyped_of_typed ((CallFill.typed_root (roots E.root)).symm.trans typedU),
      (holdsFitExcept_same (StateProof.get?_of_same_root _ (roots E.root))).symm.trans filled⟩

/-- Both sides of the callee's comparison use the same map at the
last event boundary. The additional parameter-root equalities let a
projected range use the covering entry even when its length has no
address. The written argument snapshots need not coincide. -/
theorem CheckedCall.entryApart {d : RowDone C P Ty} {cb : Body Ty}
    {fa : Nat} {ws : List (RPlace Ty)} {e : Ev Ty} {fresh : ActId}
    (h : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb)
    (sub : e.calledRow d.R.prog = some (substRow cb (callActuals e) (callOffset e), ws))
    (bind : EntryBindings cb d.store fresh args) :
    rowsApartHeld (bindArgs d.store fresh args) cb fresh = true := by
  obtain ⟨_, _, prior, _, cut, good, shared, facts, roots⟩ := d.sharedBeforeLast last
  obtain ⟨params, comp⟩ := d.reached.comparedRows d.body d.atNode d.state last body sub
  exact h.rowsApart bind params comp good shared facts roots d.grounded (StatesApart.at_boundary d.toRowContext cut)
    (h.rowBefore (d := d) last callee body cut)

/-- What an entry `r` of the row of the function a call calls lets it write
through the value it is passed, seen from the calling frame after the call's
row. A place it writes comes from one the frame's own row writes, or from the
frame (`RowRun.WrittenFrom`), and is in a binding the call leaves live if it is
in one of the frame's. A place at a structural path of the frame comes from a
structural entry of the frame's row, and no reference still valid after the
call selects a place strictly inside it or depends on a key set at or below
it. -/
theorem RowDone.calledWrites (d : RowDone C P Ty) {e : Ev Ty} {fa i : Nat} {cb : Body Ty}
    {ws : List (RPlace Ty)} {args : List (String × Held)} {opened : Prop} {r : RowEntry} {p : RPlace Ty}
    {v : Held} {q : Place} (last : d.node.evs.getLast? = some e) (callee : e.callee = some (fa, ws))
    (body : d.R.prog[fa]? = some cb)
    (called : e.calledRow d.R.prog = some (substRow cb (callActuals e) (callOffset e), ws))
    (call : CheckedCall d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb args (callActuals e) (callOffset e))
    (output : d.output = (evStep d.context (stateBeforeLast d.context d.input d.node.evs) e).1)
    (inRow : r ∈ cb.row) (cat : r.cat = .writes)
    (row : RowActual d.context (d.R.val d.m d.f) d.m.store d.store d.f.act
      (stateBeforeLast d.context d.input d.node.evs) cb (callActuals e) (callOffset e) r i p v)
    (hq : q ∈ heldRowPlaces r.path (some v))
    (held : ∀ o, q.root = .state o → opened ∨ StateHeld.Names d.m.trace d.f o) :
    (d.toRowRun.WrittenFrom d.b.row opened q ∧ ∀ x, q.root = .binding d.f.act x →
      x ∈ (stateBeforeLast d.context d.input d.node.evs).live ∧ x ∈ d.output.live) ∧
    (d.b.structural d.R.tc (r.path.subst p) = true →
      d.toRowRun.WrittenFrom (d.b.structuralRow d.R.tc).row opened q ∧
        ∀ z ∈ d.output.holders, z.invalid = none → ∀ w, d.store.root? (.binding d.f.act z.name) = some w →
          (∀ p ∈ w.targets.getD [], machineRel.properPrefix q p = false) ∧
          (∀ p, w.base = some p → q.covers p = false) ∧ ∀ p ∈ w.selectors, q.covers p = false) := by
  have attr := d.reached.attributedWrites d.body d.atNode d.state last called
  have entry := row.substituted inRow
  rw [cat] at entry
  obtain ⟨l, sel, found⟩ := row.pick
  obtain ⟨named, under⟩ := attr i _ entry
  have source : ∀ (rows : List RowEntry),
      underRow d.R.tc d.context.proves rows true (l.extend (r.path.steps.map RowStep.toStepR)) = true →
      d.toRowRun.WrittenFrom rows opened q := fun _ under =>
    d.callWrites last callee named found under
      (d.passedStored last callee body inRow cat row sel.resolved sel.checks hq) held
  have from' := source d.b.row (under _ found)
  refine ⟨⟨from', fun name root => ?_⟩, fun structural => ?_⟩
  · have passed := (Bool.and_eq_true_iff.mp (d.comparisonAt d.finalBoundary).1.held).1
    obtain ⟨x, target, rfl⟩ := heldRowPlaces_target hq
    have localName := localWriteRoot (d := r.path) sel.holds target (under _ found) passed root
    obtain ⟨_, _, typed⟩ := sel.param
    have src := call.origin sel.actual typed sel.selection
    have initial := src.live sel.resolved localName (fun g hg hv t mem root =>
      d.reached.targetsBeforeLast d.body d.atNode d.state g hg hv t mem name root)
    have pass : Arg.ref p ∈ callActuals e := List.mem_of_getElem? sel.actual
    have formed := Creation.formed_at d.reached.1.2.1 d.body (Realized.ins_of_stateAt d.body d.state) d.atNode
    refine ⟨initial, ?_⟩
    rw [output]
    exact localArgumentLive formed (d.reached.comparedArguments d.body d.atNode d.state)
      last callee pass sel.resolved localName initial
  · refine ⟨source _ (d.reached.attributedStructural d.body d.atNode d.state last called i _
      entry structural _ found), fun z hz valid w hw => ?_⟩
    rw [output] at hz
    obtain ⟨before, tests⟩ := survivesEvent callee
      (accepted_last_event d.reached.1.1 d.toRowWhole.nodeAtNode last) hz valid
    simp only [Body.structural, Bool.not_eq_true'] at structural
    have clear := d.calledApart last callee body call row before valid hw (fun l' hl' t ht =>
      (tests _ named structural _ (by
        rw [RowComparison.resolve_row_subst]; exact List.mem_map_of_mem hl')).1 t ht) hq
      (d.calleeWriteUnfrozen last callee body inRow cat row hq)
    exact ⟨clear.1, fun y hy => clear.2 y hy, d.callKeysApart last callee body call row named before
      valid hw (fun l' hl' => (tests _ named structural l' hl').2) hq
      (from'.imp id (Or.imp id fun ⟨o, root, _, unnamed⟩ => ⟨o, root, unnamed⟩))⟩

omit [Code C P] [DecidableEq Ty] in
/-- A frame with a statement open waits at a node inside one. -/
private theorem opened_binder {g : Frame P} {fn k : Nat} {b : Body Ty}
    (point : R.nodeOf g.point = some (fn, k)) (body : R.prog[fn]? = some b)
    (opened : StateHeld.Opened R g) : (b.openBinder k).isSome = true := by
  obtain ⟨fn', k', b', x, point', body', label⟩ := opened
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point'.symm.trans point))
  obtain rfl := Option.some.inj (body'.symm.trans body)
  rw [openBinder_of_label label]
  rfl

/-- The calling frame waits on its callee: what the callee may write
(`RowDone.calledWrites`) is under the frame's own writes and leaves what the
frame holds valid where it resumes. Its structural writes end no reference
valid after the event either, the ones a join leaves invalid included. -/
theorem Realized.StepFrom.waitsForCall {fn j k fa : Nat} {b cb : Body Ty}
    {node : Node Ty} {a u : AState Ty} {e : Ev Ty} {ws : List (RPlace Ty)} {fresh : ActId}
    (h : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hs : st.frames = f :: fs) (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    (hfn : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b)
    (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (ho : R.outAt fn j = some (evStep (ctxAt R.tc (R.pr fn) b j)
      (stateBeforeLast (ctxAt R.tc (R.pr fn) b j) a node.evs) e).1)
    (hk : R.nodeOf resume = some (fn, k))
    (hed : k ∈ node.succ ∨ node.back = some k) (hu : R.stateAt fn k = some u)
    (he : node.evs.getLast? = some e) (hc : e.callee = some (fa, ws))
    (hcb : R.prog[fa]? = some cb) (hlt : f.act.2 < fresh.2)
    (hen : R.nodeOf entry = some (fa, 0))
    (updates : ∀ u : UpdatePush R,
      (writeEntryPlaces u.after.store u.body u.callee.act).all (apartFromDest [u.dest]) = true)
    (bound : m'.store = bindArgs store fresh args)
    (pushed : ∃ x, m'.strand? s = some x ∧ x.frames =
      { point := entry, act := fresh, dests, origin := f.origin } :: { f with point := resume } :: fs)
    (hrow : e.calledRow R.prog = some (substRow cb (callActuals e) (callOffset e), ws))
    (bind : EntryBindings cb store fresh args) :
    let c := ctxAt R.tc (R.pr fn) b j
    let before := stateBeforeLast c a node.evs
    CheckedCall c (R.val m f) m.store store f.act before cb args (callActuals e) (callOffset e) →
    Joins.Transfer k ((evStep c before e).1.atHeader k (reboundAt b k)) u →
    waitsHeld R.tc R.prog R.pr (bindArgs store fresh args) fn k f.act fa fresh dests = true ∧
      ∀ g ∈ (evStep c before e).1.holders, g.invalid = none → ∀ w, store.root? (.binding f.act g.name) = some w →
        ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) (cb.structuralRow R.tc) fresh,
          protectHeld [w] q = true := by
  intro c before call tr
  let ctx := h.callContext hp hm hs hr hfn hb hn ha ho
  have params := (h.1.comparedRows hb hn ha he hcb hrow).1
  have attr := h.1.attributedWrites hb hn ha he hrow
  -- The state a row entry writes in is one its reference reaches, and so one
  -- the caller's open statement holds or the caller names.
  have held : ∀ {r : RowEntry} {x : String} {v : Held} {q : Place}, (x, v) ∈ args →
      q ∈ heldRowPlaces r.path (some v) → ∀ o, q.root = .state o →
        StateHeld.Opened R { f with point := resume } ∨ StateHeld.Names ctx.m.trace ctx.f o := by
    intro r x v q passed hq o root
    obtain ⟨y, target, rfl⟩ := heldRowPlaces_target hq
    cases ht : v.targets with
    | none => simp [ht] at target
    | some ts =>
      rw [ht] at target
      exact ((StateHeld.row_leaves atomicStackHolds h.1 (h.running hp hm hs) hs hr).calls entry args dests
        resume rfl o (.inl ⟨_, v, ts, passed, ht, .inl (.inl ⟨y, target, root⟩)⟩)).imp_left And.right
  have writes : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) cb fresh,
      ctx.toRowRun.WrittenFrom b.row (StateHeld.Opened R { f with point := resume }) q ∧
        ∀ x, q.root = .binding f.act x → x ∈ before.live ∧ x ∈ (evStep c before e).1.live := fun q hq => by
    obtain ⟨r, i, p, v, l, mem, cat, sel, hx, _, _, passed⟩ := call.writeActual bind params attr hq
    exact (ctx.calledWrites he hc hcb hrow call rfl mem cat sel.toRowActual hx
      (held (List.mem_of_getElem? passed) hx)).1
  -- A structural entry of the callee substitutes to a structural path,
  -- which a structural entry of the caller covers.
  have parts : ∀ q ∈ writeEntryPlaces (bindArgs store fresh args) (cb.structuralRow R.tc) fresh,
      ctx.toRowRun.WrittenFrom (b.structuralRow R.tc).row (StateHeld.Opened R { f with point := resume }) q ∧
        ∀ z ∈ (evStep c before e).1.holders, z.invalid = none →
          ∀ w, store.root? (.binding f.act z.name) = some w →
            (∀ p ∈ w.targets.getD [], machineRel.properPrefix q p = false) ∧
            (∀ p, w.base = some p → q.covers p = false) ∧ ∀ p ∈ w.selectors, q.covers p = false := fun q hq => by
    obtain ⟨r, i, p, v, l, mem, cat, sel, hx, _, _, passed⟩ :=
      call.writeActualIn (part := cb.structuralRow R.tc) (fun _ h => (List.mem_filter.mp h).1) bind params attr hq
    obtain ⟨inRow, structural⟩ := List.mem_filter.mp mem
    exact (ctx.calledWrites he hc hcb hrow call rfl inRow cat sel.toRowActual hx
      (held (List.mem_of_getElem? passed) hx)).2 (sel.toRowActual.structural bind.distinct hx structural)
  have covered : ∀ (part : Body Ty) {q : Place},
      ctx.toRowRun.WrittenFrom part.row (StateHeld.Opened R { f with point := resume }) q →
      coverHeld f.act (b.openBinder k).isSome (writeEntryPlaces store part f.act) q = true := by
    intro part q from'
    apply coverHeld_source
    rcases from' with ⟨w, hw, cat, z, hz, covers⟩ | own | ⟨o, root, opened, _⟩
    · exact .inl ⟨z, entryWrite hw cat hz, covers⟩
    · exact .inr (.inl own)
    · exact .inr (.inr ⟨⟨o, root⟩, opened_binder (g := { f with point := resume }) hk hb opened⟩)
  obtain ⟨node', hn', formed, ctrl, _⟩ := h.realizedNode hp hm hs hr hfn hb ha
  have nodeEq := Option.some.inj (hn'.symm.trans hn)
  subst node'
  have sep := h.callDestination hp hm hs hr hfn hb hn ha he hc hcb hen ctrl updates bound pushed
    (fun q hq name root => ((writes q hq).2 name root).1)
  refine ⟨waitsAtCall (R := R) hb hn hed hu he hc hcb hlt sep (fun q hq => covered b (writes q hq).1)
    (fun q hq => covered (b.structuralRow R.tc) (parts q hq).1) ?_
    (fun q hq name root => (tr.live name).mp ((writes q hq).2 name root).2),
    fun g hg hv w hw q hq => protectHeld_of fun x hx => by
      rw [List.mem_singleton.mp hx]
      exact (parts q hq).2 g hg hv w hw⟩
  intro q hq z hz valid w hw
  obtain ⟨g', hg', name, hv, _⟩ := tr.refs z hz valid
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hg'
  rw [Holder.atHeader_name] at name
  rw [Holder.atHeader_invalid] at hv
  rw [← name] at hw
  exact (parts q hq).2 g hg hv w hw

/-- The call saving this edge supplies the checks for each actual and
both copies of every reference. The activation bound for a range base
does not depend on finding an element of the range. -/
theorem Realized.StepFrom.checkedEntry (h : R.StepFrom m s st m')
    (hp : st.pending = []) (hm : st.mode = .run) (hs : st.frames = f :: fs)
    (hr : R.result m st f = .ok store evs (.call entry args dests resume))
    {fn j fa : Nat} {b : Body Ty} {node : Node Ty} {a : AState Ty}
    {e : Ev Ty} {ws : List (RPlace Ty)}
    (hb : R.prog[fn]? = some b) (hn : b.nodes[j]? = some node) (ha : R.stateAt fn j = some a)
    (he : node.evs.getLast? = some e) (hc : e.callee = some (fa, ws))
    (hnames : args.map Prod.fst = ((R.prog[fa]?).map Body.boundNames).getD [])
    (hargs : callArgsMatch (ctxAt R.tc (R.pr fn) b j) R.prog (R.val m f) store f.act a
      node.evs evs (.call entry args dests resume) = true) :
    let act : ActId := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts)
    let c := ctxAt R.tc (R.pr fn) b j
    ∃ cb, R.prog[fa]? = some cb ∧
      e.calledRow R.prog = some (substRow cb (callActuals e) (callOffset e), ws) ∧
      EntryBindings cb store act args ∧ BasesOutside cb act args ∧
      CheckedCall c (R.val m f) m.store store f.act (stateBeforeLast c a node.evs) cb args
        (callActuals e) (callOffset e) := by
  let act : ActId := (f.origin, ((m.afterRow st.id store evs).counts f.origin).acts)
  let c := ctxAt R.tc (R.pr fn) b j
  have hat : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node) := by
    simp [nodeAt?, hb, Realized.ins_of_stateAt hb ha, hn, c, ctxAt]
  obtain ⟨hacc, _, _, htyped, _, _, _, _, hnamesOk, _⟩ := h.1.1
  have ht := typed_last_event htyped hb hn he
  obtain ⟨cb, hcb⟩ := typed_callee ht hc
  obtain ⟨hcopy, hrow, hchecked⟩ :=
    checked_call (c := c) he hc hcb ht (accepted_last_event hacc hat he) hargs
  have hmem := List.mem_of_getElem? hcb
  have hbind : EntryBindings cb store act args := by
    simp only [hcb, Option.map_some, Option.getD_some] at hnames
    exact ⟨(h.callFresh hp hm hs hr).2.2.1, boundNames_nodup hnamesOk hmem,
      hnames, hcopy⟩
  refine ⟨cb, hcb, hrow, hbind, ?_, hchecked⟩
  exact basesOutside h.1 (h.running hp hm hs) hr cb

end

end Kernel
