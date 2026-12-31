module

public import Whitefoot.OwnProofs.RowControl
public import Whitefoot.OwnProofs.RowCreate
public import Whitefoot.OwnProofs.RowShares
public import Whitefoot.OwnProofs.WaitingCreate

/-!
# Part L4: the step that gives a further handle (#1799)

`ShareStepAgrees`, for every program, from `RowEventsAgreeShared` and
`OtherStrandsAgree`. After its row a share counts one more handle, records it,
which ends no reference, and writes the handle to its event's binding.

The write is the second one of a creation. `handle_receiver` gives, in every
program, what `Creation.Installed.agrees` asks of the binding that receives a
handle, whichever event ends the node: the binding is an own-mode one of a
handle type, which is no primitive, so the write leaves valid no reference
into it but one to the whole binding, and no atomic statement is named by it.
`createStepAgrees` (`RowStepsAgree.lean`) uses both.
-/

@[expose] public section


namespace Kernel

open Creation in
/-- The own-mode binding a node's last event writes and binds receives the
value, and no valid reference of the node's output names an atomic statement's
state by it. -/
theorem Creation.receiver_at {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}
    (reach : R.Reached m) {frames callers : List (Frame P)} {f : Frame P} (stack : frames = f :: callers)
    {fn j : Nat} {b : Body Ty} {node : Node Ty} (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) (atNode : b.nodes[j]? = some node) {out : AState Ty}
    (left : R.outAt fn j = some out) {name : String} {ty : Ty} (decl : b.decl? name = some (ty, .own))
    {c : Ctx Ty} (written : ∃ u, out = (writeEffect c u (wholeOf name)).bind name) (store : Store) :
    Receiver (R.rootTy frames store) b out f.act name ty ∧ Joins.Good (· ≠ SRoot.state name) out := by
  have real := reach.1
  refine ⟨⟨decl, ?_, declared_name real.2.2.2.2.2.2.2.2.1 body decl, ?_⟩, ?_⟩
  · rw [stack]
    simp [SeqRun.rootTy, stackRootTy, point, body, decl]
  · obtain ⟨u, shape⟩ := written
    rw [shape]
    simp only [AState.bind]
    split
    · rename_i yes
      simpa using yes
    · simp
  · have lt := (List.getElem?_eq_some_iff.mp atNode).1
    obtain ⟨_, pass⟩ := Joins.final_pass_for (allow := (· ≠ SRoot.state name)) real.1 real.2.1 body
      (fun _ e => by cases e) (formation_roots_own real.2.2.2.1 body decl)
    have eq := SeqRun.outAt_of (R := R) body (pass.atNode lt).after
    rw [left] at eq
    rw [Option.some.inj eq]
    exact (pass.goodAt lt).2

open Creation in
/-- The binding a handle is written to at the end of a node: it is declared
and live, and every reference valid after the node that selects under it
selects the whole of it. -/
theorem RowControl.handle_receiver {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty)
    {callers : List (Frame P)} (frames : d.st.frames = d.f :: callers) {name : String} {ty : Ty}
    (decl : d.b.decl? name = some (ty, .own)) (handle : d.R.tc.handle ty = true)
    (out : ∃ u, d.output = (writeEffect d.context u (wholeOf name)).bind name) (store : Store) :
    Receiver (d.R.rootTy d.st.frames store) d.b d.output d.f.act name ty ∧
      ∀ (val : Valuation) (u : Store), WholeTargets d.R.tc val u d.f.act d.output name := by
  have real := d.reached.1
  have lawful : LawfulCells d.R.tc := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := real
    exact law
  have np : d.R.tc.primitive ty = false := by
    cases eq : d.R.tc.primitive ty with
    | false => rfl
    | true => exact Bool.noConfusion (handle.symm.trans (lawful.primitive_not_handle ty eq))
  obtain ⟨receives, good⟩ := receiver_at d.reached frames d.point d.body d.atNode d.out decl out store
  obtain ⟨u, shape⟩ := out
  refine ⟨receives, fun _ _ => whole_of_paths fun h hm hv l hl => ?_⟩
  have path := good.holders.paths h hm l hl
  refine ⟨path.1, by rw [Joins.known_root]; exact path.2, fun hr => survives (c := d.context) path.1 hr ?_⟩
  rw [shape] at hm
  exact valid_after_write (c := d.context) (st := u) decl np hm hv hl

namespace RowControl

/-- What the write of an owned value does to the machine: the value is at the
place, and the trace gains the write. -/
theorem owned_write {P : Type} {x mc : Machine P} {s : StrandId} {holding : List ObjId} {v : Owned} {p : Place}
    (recOn : x.record = true) (ok : lifecycleWrite x s holding p (.owned v) = .ok mc) :
    x.store.put p (some (.owned v)) = some mc.store ∧
      mc.trace = x.trace.push ⟨s, Creation.written p, x.originOf s, false⟩ := by
  refine ⟨StoreSame.lifecycleWrite_put ok, ?_⟩
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ put
    cases ok
    refine resultTrace (ended := { x with store := t }) (s := s) recOn ?_
    cases p with
    | mk r path => cases path <;> rfl
  · cases ok

/-- What a share does to the machine: the strands stay, the handle is written
to its place, and the trace gains the share and the write. -/
theorem share_ok {P : Type} {x mc : Machine P} {s : StrandId} {holding : List ObjId} {o : ObjId} {p : Place}
    (recOn : x.record = true) (ok : Kernel.share x s holding o p = .ok mc) :
    x.store.put p (some (.owned (.handle o))) = some mc.store ∧
      mc.trace = Creation.appendEvents (Creation.appendEvents x.trace s (x.originOf s) [.share o]) s
        (x.originOf s) [Creation.written p] := by
  simp only [Kernel.share] at ok
  repeat' split at ok
  all_goals first
    | (cases ok; done)
    | skip
  constructor
  · have put := StoreSame.lifecycleWrite_put ok
    rw [Machine.emit_store] at put
    exact put
  · simp only [lifecycleWrite] at ok
    split at ok
    · cases ok
      simp only [Machine.emit, Machine.setObj, recOn, ↓reduceIte]
      cases p with
      | mk r path => cases path <;> rfl
    · cases ok

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty) {callers : List (Frame P)}
  {m' : Machine P}

theorem share_event {o : ObjId} {dest : Place} {n : P} (ctl : d.ctl = .share o dest n) :
    ∃ x h, d.node.evs.getLast? = some (.handle x h) ∧ dest = Place.binding d.f.act x := by
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.2
  rw [ctl] at matched
  unfold controlMatches at matched
  generalize nodeReleases d.context d.input d.node.evs = r at matched
  obtain ⟨rels, ends⟩ := r
  simp only [Bool.and_eq_true] at matched
  have both := matched.2
  cases last : d.node.evs.getLast? with
  | none => simp [last] at both
  | some e =>
    cases e
    case handle x h =>
      simp only [last, Bool.and_eq_true, beq_iff_eq] at both
      exact ⟨x, h, rfl, both.1.1⟩
    all_goals simp [last] at both

theorem push_append (t : History) (e : Event) : t.push e = t ++ [e].toArray := by
  apply Array.ext'
  simp

omit [Code C P] [DecidableEq Ty] in
/-- An object no reference names stays one after events that end no
reference. -/
theorem tracked_inert {o : ObjId} {u : Store} : ∀ (evs : List Event) (t : History), Creation.Tracked o u t →
    (∀ x ∈ evs, ConsumeKeeps.InertKind x.kind) → Creation.Tracked o u (t ++ evs.toArray)
  | [], t, h, _ => by simpa using h
  | e :: evs, t, h, inert => by
    rw [ConsumeKeeps.append_cons_toArray]
    refine tracked_inert evs _ (h.push e fun r ts b same => ?_) fun x hx => inert x (List.mem_cons_of_mem _ hx)
    have here := inert e List.mem_cons_self
    rw [same] at here
    exact here

/-- A row that ends by writing an owned value to an own-mode binding, after
events that end no reference, keeps the invariant, where each reference valid
after the row that selects under the binding selects the whole of it. The
strand goes on along an edge of the row's node, and its frame is left with what
the node's out-state says. -/
theorem binding_agrees (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {name : String} {ty : Ty} {v : Owned} {n : P}
    (decl : d.b.decl? name = some (ty, .own)) (pending : d.ctl.pendingDest = [Place.binding d.f.act name])
    (released : d.ctl.releasedPlaces = []) (binder : d.ctl.waitingBinder d.node = [])
    (goes : Strands.EdgeTo d.R.nodeOf d.fn d.node n)
    (receives : Creation.Receiver (d.R.rootTy d.st.frames d.store) d.b d.output d.f.act name ty)
    (whole : Creation.WholeTargets d.R.tc (d.R.val d.m d.f) d.store d.f.act d.output name)
    (fit : fitsTy d.R.tc ty v = true) {mc : Machine P} {e : List Effect}
    (eq : m' = commit (mc.setStrand
      { d.st with steps := d.st.steps + 1, frames := { d.f with point := n } :: callers }) e)
    (strands : mc.strands = d.m.strands)
    (put : d.store.put (Place.binding d.f.act name) (some (.owned v)) = some m'.store) {mid : History}
    (event : ∃ evs : List Event, mid = (rowMachine d).trace ++ evs.toArray ∧
      ∀ x ∈ evs, ConsumeKeeps.InertKind x.kind) {sid a : StrandId}
    (trace : m'.trace = mid.push ⟨sid, Creation.written (Place.binding d.f.act name), a, false⟩) :
    d.R.AllAgree m' ∧ d.R.LeftWith m' d.f := by
  have pend := d.running.2.2.2.1
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  have after := after_row d row
  have below := waits_after_row d frames waits
  have ranges : rangesWellFormed d.store = true := ExitOthers.rangesWellFormed_of_frameAgrees after
  rw [pending, released, binder] at after
  rw [pending] at below
  have own : d.b.isOwn name = true := by simp [Body.isOwn, decl]
  have store : m'.store = d.store.setRoot (.binding d.f.act name) (some (.owned v)) := by
    have whole := put
    rw [Place.binding, Store.put_root] at whole
    exact (Option.some.inj whole).symm
  -- no reference names some object, which stands for the one a creation makes
  obtain ⟨u, free⟩ := Creation.tracked_unused (u := d.store) (t := (rowMachine d).trace) fun r x ts hr ht => by
    obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAfter d.reached d.running d.ran _ _ _ hr ht
    exact ⟨i, last⟩
  have tracked : Creation.Tracked u d.store mid := by
    obtain ⟨evs, rfl, inert⟩ := event
    exact tracked_inert evs _ free inert
  have outside : passedRefsOutside d.store d.f.act = true := by
    have parts := after
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at parts
    exact parts.1.2.2.1
  have order := StackOrder.activationOrder d.reached mem
  rw [frames] at order
  have older : ∀ g ∈ callers, d.R.order.rank g.act < d.R.order.rank d.f.act := fun g hg =>
    ((List.pairwise_cons.mp order).1 g hg).2
  have types : d.R.rootTy d.st.frames m'.store = d.R.rootTy d.st.frames d.store :=
    WaitingCreate.landed_types d.reached mem frames rfl d.point d.body own put
  have top : frameAgrees d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act
      [] [] d.output = true := by
    rw [types]
    have install : Creation.Installed u d.f.act name d.store m'.store mid v :=
      ⟨store, tracked, outside, receives.user⟩
    exact install.agrees receives fit whole (ConsumeKeeps.frameAgrees_inert (fun _ hq => hq) event after) sid a trace
  refine ⟨allAgree_of_others others h (acting_found h eq strands rfl) (fun _ => ?_)
    (fun _ t x old new => none_started h eq strands rfl t x old new), left_with d top⟩
  refine stack_quiet (Strand.awaited_run d.running.2.2.2.2.1) ?_
  show d.R.StackAgrees m' [] (pendingPlaces d.st.pending) _
  have settled : pendingPlaces d.st.pending = [] := by rw [pend]; rfl
  rw [settled]
  refine advance d h frames (cs := d.f.children) goes (acting_found h eq strands rfl) rfl top ?_
  · -- the frames that wait
    let between : Machine P := { rowMachine d with store := d.store, trace := mid }
    have held : (d.R.valuedAt d.m).SuspendedAgree between d.st.frames [Place.binding d.f.act name] d.f callers :=
      waits_inert d (n := rowMachine d) (m' := between)
        (Machine.afterRow_store d.m d.strand d.store d.events).symm event below
    refine localWriteBelow (R := d.R) (x := between) (s := sid) (a := a) (name := name) (v := v)
      (d := Place.binding d.f.act name) (fun _ h => List.mem_singleton.mp h) rfl receives.user store trace ?_ ?_ ?_ ranges types older held
    · rintro ⟨r, x⟩ hx low
      cases x with
      | owned => exact True.intro
      | ref q =>
        obtain ⟨b, y, rfl, sel⟩ := StackOrder.refsAfterRow d.reached d.running d.ran hx (ts := [q]) rfl
        exact WaitingCreate.below_of_accessible (sel.1 q (List.mem_singleton_self q)) low
      | range q es =>
        obtain ⟨b, y, rfl, sel⟩ := StackOrder.refsAfterRow d.reached d.running d.ran hx (ts := es) rfl
        have base := sel.2 q (by simp [Held.support, RefSupport.places, Held.base])
        exact ⟨WaitingCreate.below_of_accessible base low,
          fun z hz => WaitingCreate.below_of_accessible (sel.1 z hz) low⟩
    · exact keysAfterRow d.reached d.running d.ran _
    · intro r x ts hr ht
      obtain ⟨i, _, last, _⟩ := ExitHistory.recordedAt h.next_reached _ _ _ hr ht
      exact ⟨i, last⟩

theorem share_agrees (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {o : ObjId} {dest : Place} {n : P}
    (ctl : d.ctl = .share o dest n) : d.R.AllAgree m' ∧ d.R.LeftWith m' d.f := by
  have pend := d.running.2.2.2.1
  have res := d.ran
  have goes := control_edge d
  obtain ⟨name, g, last, target⟩ := share_event d ctl
  rw [ctl] at res goes
  -- the event's binding is an own-mode one of a handle type, written and bound last
  have typed := typed_last_event d.reached.1.2.2.2.1 d.body d.atNode last
  obtain ⟨ty, decl, handle⟩ : ∃ ty, d.b.decl? name = some (ty, .own) ∧ d.R.tc.handle ty = true := by
    simp only [evTyped] at typed
    split at typed
    · rename_i tx th decl place
      simp only [Bool.and_eq_true] at typed
      exact ⟨tx, decl, further_handle typed.1 typed.2⟩
    · cases typed
  have out : ∃ u, d.output = (writeEffect d.context u (wholeOf name)).bind name := by
    rw [d.output_after, Creation.last_event last, List.foldl_append]
    exact ⟨_, rfl⟩
  obtain ⟨receives, whole⟩ := handle_receiver d frames decl handle out d.store
  -- the machine the control leaves
  have straight : d.st.redirect = [] := (exitStackOrigins C P Ty d.R d.m d.strand d.st d.reached d.running.2.1
    d.running.2.2.1).1
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h pend d.running.2.2.2.2.1 frames res
  have still : ({ d.st with steps := d.st.steps + 1, frames := d.f :: callers } : Strand P).reached dest = dest :=
    Strand.reached_nil straight dest
  simp only [applyControl, still] at control
  split at control
  case h_2 => cases control
  rename_i mc ok
  cases control
  have strands := (OwnStep.share_strands ok).trans (Machine.afterRow_strands d.m d.strand d.store d.events)
  obtain ⟨stored, traced⟩ := share_ok ((Machine.afterRow_record _ _ _ _).trans h.2.1.1) ok
  rw [Machine.afterRow_store, target] at stored
  have put : d.store.put (Place.binding d.f.act name) (some (.owned (.handle o))) = some m'.store := by
    rw [eq]
    exact stored
  obtain ⟨sid, a, trace⟩ : ∃ sid a : StrandId, m'.trace = ((rowMachine d).trace.push ⟨sid, .share o, a, false⟩).push
      ⟨sid, Creation.written (Place.binding d.f.act name), a, false⟩ := by
    rw [target, WaitingCreate.append_one, WaitingCreate.append_one] at traced
    refine ⟨d.st.id, (d.m.afterRow d.strand d.store d.events).originOf d.st.id, ?_⟩
    rw [eq]
    exact traced
  refine binding_agrees d row others h frames waits decl (by rw [ctl, target]; rfl) (by rw [ctl]; rfl)
    (by rw [ctl]; rfl) goes.2 receives (whole _ _) (by simp [fitsTy, fitsF, handle]) eq strands put
    ⟨[⟨sid, .share o, a, false⟩], push_append _ _, fun x hx => ?_⟩ trace
  rw [List.mem_singleton.mp hx]
  exact trivial

end RowControl

open RowControl

/-- `ShareStepAgrees`, from what #1514 proves. -/
theorem shareStepAgrees_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree) :
    ShareStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs o dest n h hp hm hfr hres
  exact ofRow (Q := fun R _ => R.AllAgree m') h hp hm hfr hres fun d h frames waits ctl =>
    (share_agrees d row others h frames waits ctl).1

end Kernel
