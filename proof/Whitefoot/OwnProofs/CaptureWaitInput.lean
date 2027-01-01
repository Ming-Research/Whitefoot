module

public import Whitefoot.OwnProofs.CaptureWaitBindings
public import Whitefoot.OwnProofs.RowStatements

/-! # The input still visible while a row waits for its successor -/

@[expose] public section


namespace Kernel.CaptureArrival

open RowShares StepShares SharesKept

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {d : RowDone C P Ty} {p : P} {y : Strand P}
  {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {start i : Nat}

/-- A join has no row writes. An atomic begin only writes names which
were already invalid on input. Keep each chosen input witness even if
the output will invalidate it before resumption. -/
theorem Paused.input (wait : Paused d p y)
    (prior : Paths entry d.R.tc (d.R.val d.m d.f) d.m.store (d.R.rootTy d.st.frames d.m.store)
      d.f.act G d.b d.input) :
    Paths entry d.R.tc (d.R.val d.m d.f) d.store (d.R.rootTy d.st.frames d.store)
      d.f.act G d.b d.input := by
  have control : controlMatches d.context d.fn d.R.prog d.R.nodeOf (d.R.val d.m d.f)
      d.input d.node.evs d.store d.f.act d.ctl = true := by
    have acts := d.toRowWhole.stepChecks.1
    simp only [stepActs, Bool.and_eq_true] at acts
    exact acts.2
  cases wait.mode with
  | all ctl _ =>
    rw [ctl] at control
    unfold controlMatches at control
    generalize nodeReleases d.context d.input d.node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    have last : d.node.evs.getLast? = some .join := by
      have check := (Bool.and_eq_true_iff.mp control).2
      split at check
      · assumption
      · cases check
    rw [(RowControl.join_silent d last (.inl rfl)).1]
    exact prior
  | one ctl _ _ _ _ =>
    rw [ctl] at control
    unfold controlMatches at control
    generalize nodeReleases d.context d.input d.node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    have last : ∃ x, d.node.evs.getLast? = some (.joinOne x) := by
      have check := (Bool.and_eq_true_iff.mp control).2
      split at check
      · exact ⟨_, by assumption⟩
      · cases check
    obtain ⟨x, atEnd⟩ := last
    rw [(RowControl.join_silent d atEnd (.inr ⟨x, rfl⟩)).1]
    exact prior
  | guard ctl _ =>
    have edge := RowControl.control_edge d
    rw [ctl] at edge
    obtain ⟨x, place, guard, last⟩ := edge.2
    have only : d.node.evs = [.atomicBegin x place guard] := StateLanding.alone d.toRowWhole (Ev.mem_of_getLast? last) rfl
    obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
    have top : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
    have ranges := ranges_at d.running.2.1 d.history.agree d.running.2.2.1 top
    refine ⟨prior.good, ?_⟩
    intro h mem valid
    obtain ⟨w, wit, tr⟩ := prior.selected h mem valid
    have facts := prior.good.holders.paths h mem w.loc wit.1.2.2.1
    have fresh := begin_unheld d.reached d.running stack d.point d.body d.atNode d.state only mem valid
    refine ⟨w, witness_moved wit (RowEdit.known_outside wit.1 fun _ => rfl) facts.known facts.suffix ranges ?_ ?_ (begin_roots d only)
      (fun n hn => binder_untyped (d := d.toRowRun) (binder_mem (d := d.toRowRun) only hn) d.store)
      fresh ?_, tr⟩
    · intro q hq o
      exact atomicSources_holder (d.toRowWhole.outside_state d.reached).1 (by simp [Node.beginsAtomic, only])
        mem valid wit.1.1 hq o
    · exact fun r hr => rootTy_off_state d.R d.st.frames d.m.store d.store hr
    · intro name hit
      have machine := Creation.entry_machine name
      rw [binder_user (d := d.toRowRun) only hit] at machine
      cases machine

variable [PointReading P]

/-- Use one source account twice. The head still speaks at its input
point, while the output is saved for conversion after the last wait. -/
theorem WaitingOn.accounts {previous : List (Nat × Nat)}
    (history : WaitingOn d p ms ss start i y)
    (account : Account d.R.toRealized d.m d.f.act entry previous (d.R.val d.m d.f))
    (shape : CaptureFresh.sourceShape d.b = true) (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (now : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms i))
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1))) :
    (∃ G chosen, Delivery d entry G chosen d.store (d.R.rootTy d.st.frames d.store)) ∧
      Account d.R.toRealized (ms i) d.f.act entry [] (d.R.val d.m d.f) := by
  obtain ⟨_, _, _, look, paused⟩ := history.current
  obtain ⟨f, rest, frames, act, point, stack⟩ := paused.stack
  have top : d.f ∈ d.st.frames := by rw [stack]; exact List.mem_cons_self
  obtain ⟨G, prior⟩ := account.at_frame (R := d.R) free before d.running.2.2.1 top d.point d.body d.state
  refine ⟨⟨G, delivery_of_row d shape (prior.choices fun _ => rfl)⟩, ?_⟩
  have input := paused.input prior
  have current : Paths entry d.R.tc (d.R.val d.m d.f) (ms i).store
      (d.R.rootTy y.frames (ms i).store) d.f.act G d.b d.input := by
    refine ⟨input.good, ?_⟩
    intro h mem valid
    obtain ⟨w, wit, tr⟩ := input.selected h mem valid
    exact ⟨w, history.older past mem valid wit, tr⟩
  have member : f ∈ y.frames := by rw [frames]; exact List.mem_cons_self
  have pos : d.R.nodeOf f.point = some (d.fn, d.j) := by rw [point]; exact d.point
  rw [← act] at current ⊢
  exact (Paths.account (R := d.R) (m := d.m) (old := d.R.val d.m d.f) current free now look
    member pos d.body d.state (by simp) (.inl rfl)).1

end Kernel.CaptureArrival
