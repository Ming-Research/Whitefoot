import Whitefoot.OwnProofs.RowControl
import Whitefoot.OwnProofs.StateHeld

/-!
# Part L4: the steps that join strands and that begin and end an atomic statement (#1799)

`JoinStepAgrees`, `AtomicBeginStepAgrees` and `AtomicEndStepAgrees`, for every
program, from `RowEventsAgreeShared` and `OtherStrandsAgree`. None of the three
writes the store after its row.

* A join's row accesses nothing, so the frame waits at the join's node in the
  store and the trace it had, and agrees with the state on entry as before.
* A begin's row binds the statement's reference, and the frame waits at the
  begin's node, judged at the state on entry to it. No statement is open
  there (`Body.atomicsClosed`), so that state holds no valid reference by the
  binding's name (`trackedAt`), and every other one it holds is held after the
  event too.
* An end leaves the frame at the node after it, judged at the state the event
  leaves, in which no reference rooted at the statement's state is valid. The
  completion ends the references into the object's state, and none of those the
  strand's frames hold valid is one (`ended_unused`).
-/

namespace Kernel
namespace RowControl

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty) {callers : List (Frame P)}
  {m' : Machine P}

/-! ## A row of one event that accesses nothing -/

/-- The row of a node whose one event accesses nothing leaves the store and the
trace as they were. -/
theorem event_silent {e : Ev Ty} (last : d.node.evs.getLast? = some e) (stands : e.standsAlone = true)
    (nothing : nodeAccesses d.widths d.context d.input [e] = []) : d.store = d.m.store ∧ d.events = [] := by
  have only : d.node.evs = [e] := StateLanding.alone d.toRowWhole (Ev.mem_of_getLast? last) stands
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have access := acts.1.2
  rw [only, nothing] at access
  have quiet : RowEvent.accesses d.events = [] := by
    cases accs : RowEvent.accesses d.events with
    | nil => rfl
    | cons a as => simp [accs, accessesMatch] at access
  exact silent_row d.result quiet

/-! ## The end of an atomic statement -/

/-- A reference a completion finds valid, whose selection lies in no object's
state, is valid after it. -/
private theorem completed_valid {n : Machine P} (logged : ExitHistory.Logged n.store n.trace) {trace : History}
    (events : ∃ evs : List Event, trace = n.trace ++ evs.toArray ∧
      ∀ e ∈ evs, ConsumeKeeps.CompletionKind e.kind)
    {act : ActId} {name : String} (away : ∀ o, ¬ ExitFacts.selectsState n.store act name o) (held : Held)
    (ts : List Place) (root : n.store.root? (.binding act name) = some held) (targets : held.targets = some ts)
    (valid : refValid n.trace (.binding act name) = true) : refValid trace (.binding act name) = true := by
  obtain ⟨evs, rfl, kinds⟩ := events
  obtain ⟨i, _, last, _⟩ := logged _ held ts root targets
  refine ConsumeKeeps.refValid_extend_completion (fun q hq o same => away o ⟨held, ts, root, targets, ?_⟩) evs kinds
    _ i last valid
  rcases List.mem_append.mp hq with target | support
  · exact .inl (.inl ⟨q, target, same⟩)
  · rcases List.mem_append.mp support with base | selector
    · obtain ⟨b, isBase, rfl⟩ := List.mem_map.mp base
      exact .inl (.inr ⟨b, Option.mem_toList.mp isBase, same⟩)
    · exact .inr ⟨q, selector, same⟩

theorem atomicEnd_agrees (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {n : P} (ctl : d.ctl = .atomicEnd n) :
    d.R.AllAgree m' ∧ d.R.LeftWith m' d.f := by
  have pend := d.running.2.2.2.1
  have res := d.ran
  have after := after_row d row
  have below := waits_after_row d frames waits
  have goes := control_edge d
  rw [ctl] at res after below goes
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h pend d.running.2.2.2.2.1 frames res
  simp only [applyControl] at control
  split at control
  · rename_i mc ps ends
    cases control
    obtain ⟨ext, none⟩ := complete_extends ends
    obtain ⟨unused, belowUnused⟩ := ended_unused d.toRowWhole frames ctl
    have still : d.store = d.m.store := by
      have acts := d.toRowWhole.stepChecks.1
      simp only [stepActs, Bool.and_eq_true] at acts
      have matched := acts.2
      rw [ctl] at matched
      obtain ⟨x, last⟩ := HoldingChanges.controlMatches_atomicEnd matched
      exact (event_silent d last rfl rfl).1
    have logged : ExitHistory.Logged (rowMachine d).store (rowMachine d).trace := by
      rw [Machine.afterRow_store]
      exact ExitHistory.recordedAfter d.reached d.running d.ran
    have strands := ext.strands.trans (Machine.afterRow_strands d.m d.strand d.store d.events)
    have store : m'.store = d.store := by
      rw [eq]
      exact ext.store.trans (Machine.afterRow_store d.m d.strand d.store d.events)
    have events : ∃ evs : List Event, m'.trace = (rowMachine d).trace ++ evs.toArray ∧
        ∀ e ∈ evs, ConsumeKeeps.CompletionKind e.kind := by
      rw [eq]
      exact ext.trace ((Machine.afterRow_record _ _ _ _).trans h.2.1.1)
    have top : frameAgrees d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act
        [] [] d.output = true := by
      rw [store]
      refine ConsumeKeeps.frameAgrees_kept (fun _ hq => hq) (fun g mem valid held ts root => ?_) after
      refine completed_valid logged events (fun o uses => unused g mem valid o ?_) held ts
        (by rw [Machine.afterRow_store]; exact root)
      rw [Machine.afterRow_store] at uses
      exact uses
    refine ⟨allAgree_of_others others h (acting_found h eq strands rfl) (fun _ => ?_)
      (fun _ t x old new => none_started h eq strands rfl t x old new), left_with d top⟩
    have owes : pendingPlaces (ps ++ d.st.pending) = [] := by rw [pend, List.append_nil, none]
    refine stack_quiet (Strand.awaited_run d.running.2.2.2.2.1) ?_
    show d.R.StackAgrees m' [] (pendingPlaces (ps ++ d.st.pending)) _
    rw [owes]
    refine advance d h frames (cs := d.f.children) goes.1 (acting_found h eq strands rfl) rfl top ?_
    · refine ConsumeKeeps.suspendedAgree_kept (R := d.R) (store.trans (Machine.afterRow_store _ _ _ _).symm) callers []
        d.f (fun g mem fn j b a point body state x hx valid held ts root => ?_) below
      refine completed_valid logged events (fun o uses => belowUnused g mem fn j b a point body state x hx valid o ?_)
        held ts root
      rw [Machine.afterRow_store, still] at uses
      exact uses
  · cases control

/-! ## A join -/

/-- The row of a node whose one event is a join leaves the store and the trace
as they were. -/
theorem join_silent {e : Ev Ty} (last : d.node.evs.getLast? = some e) (join : e = .join ∨ ∃ x, e = .joinOne x) :
    d.store = d.m.store ∧ d.events = [] := by
  rcases join with rfl | ⟨x, rfl⟩ <;> exact event_silent d last rfl rfl

theorem join_agrees (others : OtherStrandsAgree) (h : d.R.StepFrom d.m d.strand d.st m')
    (frames : d.st.frames = d.f :: callers) (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers)
    {e : Ev Ty} (last : d.node.evs.getLast? = some e) (join : e = .join ∨ ∃ x, e = .joinOne x)
    {mode : Mode P} {cs : List StrandId} {eff : List Effect}
    (eq : m' = commit ((rowMachine d).setStrand
      { d.st with steps := d.st.steps + 1, mode, frames := { d.f with children := cs } :: callers }) eff)
    (quiet : ({ d.st with mode } : Strand P).awaited = []) : d.R.AllAgree m' := by
  have pend := d.running.2.2.2.1
  obtain ⟨same, silent⟩ := join_silent d last join
  have strands := Machine.afterRow_strands d.m d.strand d.store d.events
  have store : m'.store = d.m.store := by
    rw [eq, ← same]
    exact Machine.afterRow_store d.m d.strand d.store d.events
  have trace : m'.trace = d.m.trace := by
    obtain ⟨new, grows, from_row⟩ := ExitSeparate.afterRow_new d.m d.strand d.store d.events h.2.1.1
    have empty : new = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨ev, hev, _⟩ := from_row z hz
      rw [silent] at hev
      cases hev
    rw [eq]
    show (d.m.afterRow d.strand d.store d.events).trace = _
    rw [grows, empty]
    simp
  refine allAgree_of_others others h (acting_found h eq strands rfl) (fun _ => ?_)
    (fun _ t x old new => none_started h eq strands rfl t x old new)
  refine stack_quiet quiet ?_
  show d.R.StackAgrees m' [] (pendingPlaces d.st.pending) _
  rw [pend]
  refine stay d h frames (cs := cs) (acting_found h eq strands rfl) rfl ?_ ?_
  · rw [store, trace]
    exact d.agrees
  · exact (Realized.suspendedAgree_valuedAt (R := d.R) (m := d.m) (x := m') (y := d.m) store.symm trace.symm []
      d.f callers (fun _ _ => rfl)).mpr waits

/-! ## The begin of an atomic statement -/

omit [DecidableEq Ty] in
/-- The states bindings wait for are no holes of a variable of another name. -/
theorem referentHoles_apart {ws : List (String × Place)} {name : String} {holes : List Place}
    (apart : ∀ w ∈ ws, w.1 ≠ name) : referentHoles ws name holes = holes := by
  unfold referentHoles
  rw [List.filterMap_eq_nil_iff.mpr ?_, List.nil_append]
  rintro ⟨x, q⟩ hw
  simp [apart (x, q) hw]

/-- A frame that agrees with a state in which some names were bound as references
agrees with the state before, where that held no valid reference of those
names. -/
theorem frameAgrees_unbound {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace : History}
    {rootTy : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place} {a a' : AState Ty}
    {ws : List (String × Place)} (live : a'.live = a.live)
    (still : ∀ g ∈ a.holders, g.invalid = none → g ∈ a'.holders)
    (fresh : ∀ g ∈ a.holders, g.invalid = none → ∀ w ∈ ws, w.1 ≠ g.name)
    (h : frameAgrees tc val store trace rootTy b act holes releasing a' ws = true) :
    frameAgrees tc val store trace rootTy b act holes releasing a = true := by
  unfold frameAgrees at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨fit, owners⟩, ⟨rows, typed⟩, formed⟩, held⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ⟨rows, ?_⟩, formed⟩, List.all_eq_true.mpr fun g mem => ?_⟩
  · unfold fitsIn liveFit at fit ⊢
    rwa [live] at fit
  · unfold ownersLive at owners ⊢
    rwa [live] at owners
  · unfold refsTyped at typed ⊢
    simp only [Bool.and_eq_true] at typed ⊢
    refine ⟨typed.1, List.all_eq_true.mpr fun g mem => ?_⟩
    cases valid : g.invalid with
    | some _ => rfl
    | none =>
      have one := List.all_eq_true.mp typed.2 g (still g mem valid)
      rw [valid] at one
      exact one
  · cases valid : g.invalid with
    | some _ => rfl
    | none =>
      have one := List.all_eq_true.mp held g (still g mem valid)
      simp only [valid] at one ⊢
      rw [referentHoles_apart (fresh g mem valid)] at one
      exact one

theorem atomicBegin_agrees (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {o : ObjId} {hd : Atomic} {n : P}
    (ctl : d.ctl = .atomicBegin o hd n) : d.R.AllAgree m' := by
  have pend := d.running.2.2.2.1
  have res := d.ran
  have after := after_row d row
  have below := waits_after_row d frames waits
  have goes := control_edge d
  rw [ctl] at res after below goes
  obtain ⟨_, x, q, gs, last⟩ := goes
  have mem := Ev.mem_of_getLast? last
  have only := StateLanding.alone d.toRowWhole mem rfl
  -- no statement is open at the begin, so the state on entry holds no valid reference by its bindings' names
  have binder := StateLanding.begin_binder d.toRowWhole mem
  obtain ⟨lj, out, label, opens, _⟩ := StateLanding.alone_labels d.toRowWhole atomicStackHolds frames only
    (StateLanding.atomic_of_binder binder)
  obtain ⟨rfl, _⟩ := StateLanding.begin_open opens
  have tracked := StateHeld.tracked_in atomicStackHolds d.reached d.running frames d.fn d.j d.b d.input d.point
    d.body d.state
  have fresh : ∀ g ∈ d.input.holders, g.invalid = none → ∀ y ∈ (Ev.atomicBegin x q gs).begun, g.name ≠ y := by
    intro g hg valid y hy name
    obtain ⟨_, opened, _⟩ := (tracked.2.2.1 y (StateLanding.begun_binder d.toRowWhole mem hy) g hg name valid).1
    rw [label] at opened
    cases opened
  have output : d.output = d.input.bindStates (gs.named x q) := by
    rw [d.output_after, only]
    rfl
  have waiting : ∀ w ∈ (Control.atomicBegin o hd n : Control P).waitingBinder d.node,
      w.1 ∈ (Ev.atomicBegin x q gs).begun := by
    have one : d.node.evs = [.atomicBegin x q gs] := only
    intro w hw
    simp only [Control.waitingBinder, one] at hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Ev.target_begun x q gs
    · obtain ⟨⟨⟨y, p⟩, i⟩, both, rfl⟩ := List.mem_map.mp hw
      exact Ev.mem_begun.mpr (.inr ⟨p, (List.of_mem_zip both).1⟩)
  rw [output] at after
  have entry := frameAgrees_unbound (AState.bindStates_live _ _)
    (fun g hg valid => AState.mem_bindStates.mpr (.inl ⟨hg, fun y hy =>
      fresh g hg valid y.1 (List.mem_map.mpr ⟨y, hy, rfl⟩)⟩))
    (fun g hg valid w hw same => fresh g hg valid w.1 (waiting w hw) same.symm) after
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h pend d.running.2.2.2.2.1 frames res
  simp only [applyControl] at control
  split at control
  · cases control
  split at control
  · rename_i mc begins
    cases control
    have ext := begins_extends begins
    have strands := ext.strands.trans (Machine.afterRow_strands d.m d.strand d.store d.events)
    have store : m'.store = d.store := by
      rw [eq]
      exact ext.store.trans (Machine.afterRow_store d.m d.strand d.store d.events)
    have events : ∃ evs : List Event, m'.trace = (rowMachine d).trace ++ evs.toArray ∧
        ∀ e ∈ evs, ConsumeKeeps.InertKind e.kind := by
      rw [eq]
      exact ext.trace ((Machine.afterRow_record _ _ _ _).trans h.2.1.1)
    refine allAgree_of_others others h (acting_found h eq strands rfl) (fun _ => ?_)
      (fun _ t x old new => none_started h eq strands rfl t x old new)
    refine stack_quiet rfl ?_
    show d.R.StackAgrees m' [] (pendingPlaces d.st.pending) _
    have settled : pendingPlaces d.st.pending = [] := by rw [pend]; rfl
    rw [settled]
    refine stay d h frames (cs := d.f.children) (acting_found h eq strands rfl) rfl ?_ ?_
    · rw [store]
      exact ConsumeKeeps.frameAgrees_inert (fun _ hq => hq) events entry
    · exact waits_inert d (store.trans (Machine.afterRow_store _ _ _ _).symm) events below
  · cases control

end RowControl

open RowControl

/-- `AtomicEndStepAgrees`, from what #1514 proves. -/
theorem atomicEndStepAgrees_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree) :
    AtomicEndStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs n h hp hm hfr hres
  exact ofRow (Q := fun R _ => R.AllAgree m') h hp hm hfr hres (fun _ e => by cases e) fun d h frames waits ctl =>
    (atomicEnd_agrees d row others h frames waits ctl).1

/-- `JoinStepAgrees`, from what #1514 proves. -/
theorem joinStepAgrees_of_obligations (others : OtherStrandsAgree) : JoinStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs ctl h hp hm hfr hres kind
  have plain : ∀ n, ctl ≠ .goto n := by
    rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> intro _ e <;> cases e
  refine ofRow (Q := fun R _ => R.AllAgree m') h hp hm hfr hres plain fun d h frames waits ctl => ?_
  have pend := d.running.2.2.2.1
  have res := d.ran
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.2
  rcases kind with ⟨n, rfl⟩ | ⟨p, n, rfl⟩
  · rw [ctl] at res matched
    obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h pend d.running.2.2.2.2.1 frames res
    simp only [applyControl] at control
    cases control
    exact join_agrees d others h frames waits (Strands.controlMatches_join matched) (.inl rfl) eq rfl
  · rw [ctl] at res matched
    obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h pend d.running.2.2.2.2.1 frames res
    obtain ⟨x, last, _⟩ := Strands.controlMatches_joinOne matched
    simp only [applyControl] at control
    split at control
    · cases control
      exact join_agrees d others h frames waits last (.inr ⟨x, rfl⟩) eq rfl
    · cases control

/-- `AtomicBeginStepAgrees`, from what #1514 proves. -/
theorem atomicBeginStepAgrees_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree) :
    AtomicBeginStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs o hd n h hp hm hfr hres
  exact ofRow (Q := fun R _ => R.AllAgree m') h hp hm hfr hres (fun _ e => by cases e) fun d h frames waits ctl =>
    atomicBegin_agrees d row others h frames waits ctl

end Kernel
