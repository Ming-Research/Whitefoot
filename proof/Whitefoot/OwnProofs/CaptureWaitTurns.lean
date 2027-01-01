module

public import Whitefoot.OwnProofs.CaptureDelivery
public import Whitefoot.OwnProofs.StepSharesWaits
public import Whitefoot.ConcurrencyProof.ReplaySteps

/-! # The turn entering a wait and the turn taking its continuation -/

@[expose] public section


namespace Kernel.CaptureArrival

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {d : RowDone C P Ty} {p : P} {m n : Machine P} {y : Strand P}

/-- The children come from the entering frame. Only the observations of
an atomic guard may change between its begin and its acquisition. -/
inductive Awaiting (d : RowDone C P Ty) (p : P) (mode : Mode P) : Prop where
  | all (ctl : d.ctl = .join p) (wait : mode = .joining d.f.children [] p)
  | one {q : Place} {i : StrandId} {child : Strand P} (ctl : d.ctl = .joinOne q p)
      (mem : i ∈ d.f.children) (found : d.m.strand? i = some child) (result : child.resultTo = some q)
      (wait : mode = .joining [i] [] p)
  | guard {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} (ctl : d.ctl = .atomicBegin o hd p)
      (wait : mode = .atomic o hd seen p)

structure Paused (d : RowDone C P Ty) (p : P) (y : Strand P) : Prop where
  empty : y.pending = []
  stack : ∃ f rest, y.frames = f :: rest ∧ f.act = d.f.act ∧ f.point = d.f.point ∧
    d.st.frames = d.f :: rest
  mode : Awaiting d p y.mode

theorem Paused.halted {d : RowDone C P Ty} {p : P} {y : Strand P} (h : Paused d p y) : Halted y := by
  cases h.mode with
  | all _ mode | one _ _ _ _ mode => exact .join mode
  | guard _ mode => exact .guard mode

omit [Code C P] in
private theorem replaced_strand {s : StrandId} {st x : Strand P}
    (look : m.strand? s = some st) (set : n.strands = Strands.setL m.strands x) (id : x.id = st.id) :
    n.strand? s = some x := by
  change Strands.strandAt n.strands s = _
  rw [set]
  exact Strands.strandAt_setL_self look id.symm

theorem enter_wait (d : RowDone C P Ty) (step : stepBy d.R.code d.R.env d.m d.strand = some n)
    (kind : d.ctl = .join p ∨ (∃ q, d.ctl = .joinOne q p) ∨ (∃ o hd, d.ctl = .atomicBegin o hd p)) :
    ∃ y, n.strand? d.strand = some y ∧ Paused d p y := by
  obtain ⟨rest, stack⟩ := d.running.2.2.2.2.2
  have look := d.running.2.2.1
  have empty := d.running.2.2.2.1
  have result := d.result
  rw [d.starts] at result
  obtain ⟨u, e, control, rfl⟩ := ReplaySteps.rowNextOf step look empty d.running.2.2.2.2.1 stack result
  have strands := ReplaySteps.rowMachine_strands d.m d.st.id d.store d.events
  rcases kind with ctl | ⟨q, ctl⟩ | ⟨o, hd, ctl⟩
  · rw [ctl] at control
    have set := Strands.join_strands control
    rw [strands] at set
    exact ⟨_, replaced_strand (n := commit u e) look set rfl, empty,
      ⟨_, rest, rfl, rfl, rfl, stack⟩, .all ctl rfl⟩
  · rw [ctl] at control
    obtain ⟨i, child, mem, found, to, set⟩ := Strands.joinOne_strands control
    rw [strands] at found set
    exact ⟨_, replaced_strand (n := commit u e) look set rfl, empty,
      ⟨_, rest, rfl, rfl, rfl, stack⟩, .one ctl mem found to rfl⟩
  · rw [ctl] at control
    have set := (Strands.ctlAtomicBegin_strands control).2
    rw [strands] at set
    exact ⟨_, replaced_strand (n := commit u e) look set rfl, empty,
      ⟨d.f, rest, stack, rfl, rfl, stack⟩, .guard ctl rfl⟩

/-- A blocked attempt yields no step. Every successful turn of the
waiting strand either keeps this wait or reaches its saved point. -/
theorem Paused.turn (wait : Paused d p y) (look : m.strand? d.strand = some y)
    (step : stepBy d.R.code d.R.env m d.strand = some n) :
    ∃ z, n.strand? d.strand = some z ∧
      ((Paused d p z ∧ z.frames = y.frames ∧ n.store = m.store) ∨
       (z.mode = .run ∧ ∃ f rest, y.frames = f :: rest ∧ z.frames = { f with point := p } :: rest ∧
         f.act = d.f.act ∧ d.st.frames = d.f :: rest)) := by
  obtain ⟨f, rest, frames, act, point, orig⟩ := wait.stack
  obtain ⟨u, e, taken, rfl⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨live, ⟨st, found, running⟩, unspent⟩ := stepStrand_next_shape taken
  obtain rfl := Option.some.inj (look.symm.trans found)
  cases wait.mode with
  | guard ctl mode =>
    obtain ⟨z, set, id, _, _, _, _, _, empty, outcome⟩ :=
      Strands.atomic_record live look running unspent wait.empty mode frames taken
    refine ⟨z, replaced_strand (n := commit u e) look set id, ?_⟩
    rcases outcome with ⟨_, stay, _, again⟩ | ⟨_, run, moved⟩
    · exact .inl ⟨⟨empty, ⟨f, rest, stay.trans frames, act, point, orig⟩, .guard ctl again⟩,
        stay, StackOrder.atomic_store (u := u) live look running unspent wait.empty mode taken⟩
    · exact .inr ⟨run, f, rest, frames, moved, act, orig⟩
  | all _ mode | one _ _ _ _ mode =>
    obtain ⟨z, set, id, _, _, _, _, _, _, run, moved⟩ :=
      Strands.joining_strands live look running unspent wait.empty mode frames taken
    exact ⟨z, replaced_strand (n := commit u e) look set id,
      .inr ⟨run, f, rest, frames, moved, act, orig⟩⟩

/-- Each extension records the actual source in this prefix. A different
strand may run for any number of turns. A guard may observe or reset. -/
inductive WaitingOn (d : RowDone C P Ty) (p : P) (ms : Nat → Machine P)
    (ss : Nat → StepSource) (start : Nat) : Nat → Strand P → Prop where
  | enter {y : Strand P} (source : ms start = d.m) (turn : ss start = .strand d.strand)
      (step : stepBy d.R.code d.R.env d.m d.strand = some (ms (start+1)))
      (look : (ms (start+1)).strand? d.strand = some y) (wait : Paused d p y) :
      WaitingOn d p ms ss start (start+1) y
  | other {i : Nat} {y : Strand P} (prior : WaitingOn d p ms ss start i y)
      (away : (ss i).concerns ≠ d.strand)
      (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
      (look : (ms (i+1)).strand? d.strand = some y) : WaitingOn d p ms ss start (i+1) y
  | retry {i : Nat} {y z : Strand P} (prior : WaitingOn d p ms ss start i y)
      (turn : ss i = .strand d.strand)
      (step : stepBy d.R.code d.R.env (ms i) d.strand = some (ms (i+1)))
      (look : (ms (i+1)).strand? d.strand = some z) (wait : Paused d p z) :
      WaitingOn d p ms ss start (i+1) z

theorem WaitingOn.current {ms : Nat → Machine P} {ss : Nat → StepSource} {start i : Nat}
    (history : WaitingOn d p ms ss start i y) :
    start < i ∧ ms start = d.m ∧ ss start = .strand d.strand ∧
      (ms i).strand? d.strand = some y ∧ Paused d p y := by
  induction history with
  | enter source turn _ look wait => exact ⟨Nat.lt_succ_self _, source, turn, look, wait⟩
  | other _ _ _ look ih =>
    exact ⟨Nat.lt_succ_of_lt ih.1, ih.2.1, ih.2.2.1, look, ih.2.2.2.2⟩
  | retry _ _ _ look wait ih =>
    exact ⟨Nat.lt_succ_of_lt ih.1, ih.2.1, ih.2.2.1, look, wait⟩


theorem Paused.edge (wait : Paused d p y) : Strands.EdgeTo d.R.nodeOf d.fn d.node p := by
  have edge := RowControl.control_edge d
  cases wait.mode with
  | guard ctl _ => rw [ctl] at edge; exact edge.1
  | all ctl _ | one ctl _ _ _ _ => rw [ctl] at edge; exact edge.2

/-- Consume the successor stored by this particular entering turn. The
delivered choices are indexed by the original history and the actual
post-resume store. The update starts at the last waiting machine. -/
theorem WaitingOn.resume [PointReading P]
    {ms : Nat → Machine P} {ss : Nat → StepSource} {start i : Nat}
    {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    {chosen : Holder Ty → Option (RowSelection Ty)} {rs : List (Nat × Nat)}
    {z : Strand P} (history : WaitingOn d p ms ss start i y)
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (saved : Delivery d entry G chosen (ms (i+1)).store (d.R.rootTy z.frames (ms (i+1)).store))
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms i))
    (wf : rangesWellFormed (ms (i+1)).store = true)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ a v, (a, v) ∈ rs →
      CaptureFresh.freshAt d.b k a = true)
    (same : ∀ a v w, (a, v) ∈ rs → (a, w) ∈ rs → v = w) :
    ∃ k next, d.R.nodeOf p = some (d.fn, k) ∧
      Account d.R.toRealized (ms (i+1)) d.f.act (Arrived d k G entry next) rs next ∧
      Advances d.R.toRealized (ms i) (ms (i+1)) d.f.act (d.R.val d.m d.f) next ∧
      d.f.act ∉ CapturePrefix.waitingActs (ms (i+1)) ∧
      CaptureFresh.Renews d.b k rs (d.R.val d.m d.f) next := by
  obtain ⟨_, _, _, look, wait⟩ := history.current
  have after := before.tail step
  rw [turn] at step
  obtain ⟨w, hit, result⟩ := wait.turn look (n := ms (i+1)) step
  have equal := Option.some.inj (hit.symm.trans found)
  subst w
  rcases result with ⟨again, _, _⟩ | ⟨_, f, rest, _, frames, act, _⟩
  · cases again.mode with
    | all _ mode | one _ _ _ _ mode | guard _ mode => rw [run] at mode; contradiction
  · have top : { f with point := p } ∈ z.frames := by rw [frames]; exact List.mem_cons_self
    obtain ⟨k, next, point, account, update, renews⟩ :=
      saved.land (m := ms i) free after hit top act wait.edge wf shape fresh same
    have active := running_active (R := d.R) free after hit run frames
    exact ⟨k, next, point, account, update, by rw [← act]; exact active, renews⟩

end Kernel.CaptureArrival
