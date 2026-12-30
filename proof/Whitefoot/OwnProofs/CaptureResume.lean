import Whitefoot.OwnProofs.CaptureDelayed
import Whitefoot.OwnProofs.CaptureJoinResults
import Whitefoot.OwnProofs.CaptureWaitInput

/-! # Resume from a particular earlier account on this prefix -/

namespace Kernel.CaptureArrival

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]
  {d : RowDone C P Ty} {p : P} {y z : Strand P}
  {ms : Nat → Machine P} {ss : Nat → StepSource} {start i : Nat}

theorem WaitingOn.deliver {entry : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    {chosen : Holder Ty → Option (RowSelection Ty)}
    (wait : WaitingOn d p ms ss start i y)
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (agree : d.R.AllAgree (ms i))
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (original : Delivery d entry G chosen d.store (d.R.rootTy d.st.frames d.store)) :
    rangesWellFormed (ms (i+1)).store = true ∧
      Delivery d entry G chosen (ms (i+1)).store (d.R.rootTy z.frames (ms (i+1)).store) := by
  obtain ⟨_, _, _, look, paused⟩ := wait.current
  cases paused.mode with
  | all _ mode | one _ _ _ _ mode =>
    exact wait.join_delivery past reach agree mode turn step found original
  | guard ctl mode =>
    have edge := RowControl.control_edge d
    rw [ctl] at edge
    obtain ⟨_, _, _, last⟩ := edge.2
    have only := StateLanding.alone d.toRowWhole (Ev.mem_of_getLast? last) rfl
    refine ⟨?_, wait.atomic_delivery past reach mode turn step found run only original⟩
    rw [turn] at step
    have stored := (paused.acquisition look mode step found run).1
    obtain ⟨f, rest, stack, _⟩ := paused.stack
    have top : f ∈ y.frames := by rw [stack]; exact List.mem_cons_self
    obtain ⟨_, _, taken⟩ := stepBy_next (show stepBy d.R.code d.R.env (ms i) d.strand = _ from step)
    rw [stored]
    exact SharesKept.ranges_at (stepStrand_next_shape taken).1 agree look top

variable [PointReading P]
  {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop}
  {reads : Nat → ActId → List (Nat × Nat)} {vs : Nat → ActId → Valuation}

/-- The entry account is looked up at the index carried by the wait,
not at an arbitrary occurrence of the same control. The only new
operand equations are those of the actual successor. -/
theorem WaitingOn.resume_head (wait : WaitingOn d p ms ss start i y)
    (prefixRun : Chosen d.R.toRealized ms ss tracks reads i vs)
    (source : d.R.val d.m d.f = vs start d.f.act)
    (sameValue : vs start d.f.act = vs i d.f.act)
    (sameOrigin : tracks start d.f.act = tracks i d.f.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (now : Reaches d.R.code d.R.env (Machine.start d.R.code) (ms i))
    (past : ∀ j, start < j → j < i → d.R.Reached (ms j) ∧ d.R.Arrival (ms j) ∧
      (ms j).ended = none ∧ d.R.Goes (ms j) (ss j) (ms (j+1)))
    (reach : d.R.Reached (ms i)) (agree : d.R.AllAgree (ms i))
    (turn : ss i = .strand d.strand)
    (step : stepAt d.R.code d.R.env (ms i) (ss i) = some (ms (i+1)))
    (found : (ms (i+1)).strand? d.strand = some z) (run : z.mode = .run)
    (shape : CaptureFresh.sourceShape d.b = true)
    (fresh : ∀ k, d.R.nodeOf p = some (d.fn, k) → ∀ a v, (a, v) ∈ reads (i+1) d.f.act →
      CaptureFresh.freshAt d.b k a = true)
    (same : ∀ a v w, (a, v) ∈ reads (i+1) d.f.act → (a, w) ∈ reads (i+1) d.f.act → v = w) :
    ∃ v tr, TurnLanding d.R.toRealized ms ss i d.f.act (vs i d.f.act) (tracks i d.f.act)
      (reads (i+1) d.f.act) v tr := by
  obtain ⟨lt, atStart, _⟩ := wait.current
  have initial := prefixRun.accounts start (Nat.le_of_lt lt) d.f.act
  rw [atStart, ← source, sameOrigin] at initial
  obtain ⟨⟨G, chosen, original⟩, _⟩ := wait.accounts initial free before now past
  obtain ⟨wf, saved⟩ := wait.deliver past reach agree turn step found run original
  exact wait.land (source.trans sameValue) turn step found run saved free now wf shape fresh same

end Kernel.CaptureArrival
