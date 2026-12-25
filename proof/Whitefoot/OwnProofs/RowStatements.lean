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
  leaves, in which no reference rooted at the statement's state is valid.
-/

namespace Kernel
namespace RowControl

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] (d : RowDone C P Ty) {callers : List (Frame P)}
  {m' : Machine P}

/-! ## The end of an atomic statement -/

theorem atomicEnd_agrees (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers) {n : P} (ctl : d.ctl = .atomicEnd n) :
    d.R.AllAgree m' := by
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
    have owes : pendingPlaces (ps ++ d.st.pending) = [] := by rw [pend, List.append_nil, none]
    refine stack_quiet (Strand.awaited_run d.running.2.2.2.2.1) ?_
    show d.R.StackAgrees m' [] (pendingPlaces (ps ++ d.st.pending)) _
    rw [owes]
    refine advance d h frames (cs := d.f.children) goes.1 (acting_found h eq strands rfl) rfl ?_ ?_
    · rw [store]
      exact ConsumeKeeps.frameAgrees_inert (fun _ hq => hq) events after
    · exact waits_inert d (store.trans (Machine.afterRow_store _ _ _ _).symm) events below
  · cases control

/-! ## A join -/

/-- The row of a node whose one event is a join leaves the store and the trace
as they were. -/
theorem join_silent {e : Ev Ty} (last : d.node.evs.getLast? = some e) (join : e = .join ∨ ∃ x, e = .joinOne x) :
    d.store = d.m.store ∧ d.events = [] := by
  have only : d.node.evs = [e] :=
    StateLanding.alone d.toRowWhole (Ev.mem_of_getLast? last) (by rcases join with rfl | ⟨x, rfl⟩ <;> rfl)
  have acts := d.toRowWhole.stepChecks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have access := acts.1.2
  have nothing : nodeAccesses d.widths d.context d.input d.node.evs = [] := by
    rw [only]
    rcases join with rfl | ⟨x, rfl⟩ <;> rfl
  rw [nothing] at access
  have quiet : RowEvent.accesses d.events = [] := by
    cases accs : RowEvent.accesses d.events with
    | nil => rfl
    | cons a as => simp [accs, accessesMatch] at access
  exact silent_row d.result quiet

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

/-- A frame that agrees with a state in which `x` was bound as a reference
agrees with the state before, where that held no valid reference named `x`. -/
theorem frameAgrees_unbound {tc : TypeCells Ty} {val : Valuation} {store : Store} {trace : History}
    {rootTy : Root → Option Ty} {b : Body Ty} {act : ActId} {holes releasing : List Place} {a : AState Ty}
    {x : String} {ls : List (Loc Ty)} {q : Place}
    (fresh : ∀ g ∈ a.holders, g.invalid = none → g.name ≠ x)
    (h : frameAgrees tc val store trace rootTy b act holes releasing (a.bindRef x ls) (some (x, q)) = true) :
    frameAgrees tc val store trace rootTy b act holes releasing a = true := by
  unfold frameAgrees at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨fit, owners⟩, ⟨rows, typed⟩, formed⟩, held⟩ := h
  have still : ∀ g ∈ a.holders, g.invalid = none → g ∈ (a.bindRef x ls).holders := by
    intro g mem valid
    simp only [AState.bindRef, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq]
    exact .inl ⟨mem, fresh g mem valid⟩
  refine ⟨⟨⟨fit, owners⟩, ⟨rows, ?_⟩, formed⟩, List.all_eq_true.mpr fun g mem => ?_⟩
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
      have other : (x == g.name) = false := beq_false_of_ne (fun e => fresh g mem valid e.symm)
      simp only [valid, referentHoles, other, Bool.false_eq_true, ↓reduceIte] at one ⊢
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
  -- no statement is open at the begin, so the state on entry holds no valid reference by its binding's name
  have binder := StateLanding.begin_binder d.toRowWhole mem
  obtain ⟨lj, out, label, opens, _⟩ := StateLanding.alone_labels d.toRowWhole atomicStackHolds frames only
    (StateLanding.atomic_of_binder binder)
  obtain ⟨rfl, _⟩ := StateLanding.begin_open opens
  have tracked := StateHeld.tracked_in atomicStackHolds d.reached d.running frames d.fn d.j d.b d.input d.point
    d.body d.state
  have fresh : ∀ g ∈ d.input.holders, g.invalid = none → g.name ≠ x := by
    intro g hg valid name
    have opened := (tracked.2.2.1 x binder g hg name valid).1
    rw [label] at opened
    cases opened
  have output : d.output = d.input.bindRef x [.path ⟨.state x, []⟩] := by
    rw [d.output_after, only]
    rfl
  have waiting : (Control.atomicBegin o hd n : Control P).waitingBinder d.node = some (x, ⟨.state o, []⟩) := by
    have one : d.node.evs = [.atomicBegin x q gs] := only
    simp [Control.waitingBinder, one]
  rw [output, waiting] at after
  have entry := frameAgrees_unbound fresh after
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h pend d.running.2.2.2.2.1 frames res
  simp only [applyControl] at control
  split at control
  · cases control
  split at control
  · rename_i mc begins
    cases control
    have ext := begin_extends begins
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
  exact ofRow h hp hm hfr hres (fun _ e => by cases e) fun d h frames waits ctl =>
    atomicEnd_agrees d row others h frames waits ctl

/-- `JoinStepAgrees`, from what #1514 proves. -/
theorem joinStepAgrees_of_obligations (others : OtherStrandsAgree) : JoinStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs ctl h hp hm hfr hres kind
  have plain : ∀ n, ctl ≠ .goto n := by
    rcases kind with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> intro _ e <;> cases e
  refine ofRow h hp hm hfr hres plain fun d h frames waits ctl => ?_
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
  exact ofRow h hp hm hfr hres (fun _ e => by cases e) fun d h frames waits ctl =>
    atomicBegin_agrees d row others h frames waits ctl

end Kernel
