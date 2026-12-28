import Whitefoot.OwnProofs.FrameSteps
import Whitefoot.SourceCallRows
import Whitefoot.DescribeProof.Others
import Whitefoot.DescribeProof.CallerRecords

/-! # A caller that waits for a call is given no reference

From the row by which an activation left for a call to the machine in which the
call ended, no step puts a reference into a binding of the activation: the row
only reads and consumes (`SiteCode.call_records`), its control records
bindings of the activation it begins alone (`FrameSteps.control_after`), and
until the call returns no row of the activation is executed
(`FrameSteps.source_quiet`). So a reference the caller has when the call ends
is one it had when it made the call (`called_quiet`), at the same place of the
trace. -/

namespace Kernel
namespace WaysKept

open FrameSteps DescribeProof Others

section Machine

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-- From the machine `x` to a later one before which strand `s` came to no row
of its activation `act`, no binding of the activation gets a reference. -/
theorem waiting_quiet (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Reached n)
    {x : Machine P} {later : List (Machine P)} {s : StrandId} {act : ActId} (strand : act.1 = s)
    (old : FrameStep.Allocated x act) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ h, h.act = act → ¬ Ready n s h) →
      Quiet act x.trace y.trace ∧ FrameStep.Allocated y act := by
  intro before
  induction before with
  | nil =>
    intro y _ sub _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact ⟨fun _ => rfl, old⟩
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact ⟨fun _ => rfl, old⟩
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    obtain ⟨quiet, mid⟩ := ih y0 earlier shorter fun n rest sub' =>
      none_ n rest (sub'.trans (List.suffix_cons _ _))
    have path := newest_reached earlier
    have reach := good y0 path
    refine ⟨quiet.trans (source_quiet reach step mid fun t st f _ run done own => ?_), ?_⟩
    · obtain ⟨_, live, found, pending, mode, rest, frames⟩ := run
      have same : t = s := by
        rw [← strand, ← own]
        refine ((ExitHistory.frame_ids reach live (List.mem_of_find?_eq_some found) f ?_).trans
          (ExitOthers.strand_id found)).symm
        rw [frames]
        exact List.mem_cons_self
      subst same
      refine none_ y0 before (List.suffix_refl _) ?_ f own ⟨live, st, found, done, pending, mode, rest, frames⟩
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    · have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches path (FrameStep.inv_start R.code)) step
      exact ⟨Nat.lt_of_lt_of_le mid.1 (rel.grow act.1).1, FrameStep.reservedGrow mid.2 fun z => (rel.grow z).2⟩

end Machine

section Source

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- A row that leaves for a callee puts no reference into a root. -/
theorem calls_bind_none {g : Frame SourcePt} {strand : Strand SourcePt} {made : Machine SourcePt} {store : Store}
    {events : List RowEvent} {c : Control SourcePt} (calls : c.Calls)
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events c) :
    ∀ r ts b, RowEvent.refBind r ts b ∉ events :=
  fun _ _ _ mem => SiteCode.call_records (R.code src) calls row _ mem

/-- From the row by which activation `act` left the machine `made` for a callee
with a body to a later machine `n`, before which it executed no row again, no
binding of it gets a reference, and it is one that `made` had numbered. -/
theorem called_quiet (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {s : StrandId}
    {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt} (calls : c.Calls)
    (row : CallRow R src prior s act made earlier g strand store events c) {n : Machine SourcePt}
    {later : List (Machine SourcePt)} (before : (n :: later) <:+ prior) (after : earlier.length < later.length) :
    Quiet act made.trace n.trace ∧ FrameStep.Allocated made act := by
  have good : ∀ n, Reaches (R.started src start received) env (Machine.start (R.started src start received)) n → (w.realized src env start received).Reached n :=
    fun n reach => (h.runsAt free reach).owned.1
  have within := before.trans sub
  have exn := execution_suffix ms n later ex within
  have inside : (made :: earlier) <:+ (n :: later) := by
    refine List.suffix_of_suffix_length_le row.before before ?_
    simp only [List.length_cons]
    omega
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  have reached := good made reach
  have plain : ∀ (x : Machine SourcePt) (rest : List (Machine SourcePt)), (x :: rest) <:+ ms → ∀ f, Ready x s f →
      f.readAct = f.act := fun x rest sub' f ready =>
    read_ready (h.runsAt free (newest_reached (execution_suffix ms x rest ex sub'))).toLandsAt ready
  have own : g.act = act := (plain made earlier (row.before.trans sub) g row.ready).symm.trans row.own
  obtain ⟨live, st, found, done, pending, mode, callers, frames⟩ := id row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  have mem : strand ∈ made.strands := List.mem_of_find?_eq_some found
  have top : g ∈ strand.frames := by
    rw [frames]
    exact List.mem_cons_self
  have allocated : FrameStep.Allocated made act := by
    rw [← own]
    refine ⟨StackOrder.counted reached mem top, ?_⟩
    rw [← StackOrder.frameOrigin reached mem g top]
    exact (FrameStep.inv_reaches reach (FrameStep.inv_start (R.started src start received))).frames strand mem g top
  have on : act.1 = s := by
    rw [← own]
    exact (ExitHistory.frame_ids reached live mem g top).trans (ExitOthers.strand_id found)
  have run : RunningFrame (R.started src start received) env made s strand g := ⟨reach, live, found, pending, mode, callers, frames⟩
  -- The machine after the row is the next one, or the strand still comes to it.
  obtain ⟨n1, sub1, from_, step⟩ := next_machine (n :: later) made earlier exn inside
    (by simp only [List.length_cons]; omega)
  have rel := FrameStep.stepAt_rel (FrameStep.inv_reaches reach (FrameStep.inv_start (R.started src start received))) step
  have allocated1 : FrameStep.Allocated n1 act :=
    ⟨Nat.lt_of_lt_of_le allocated.1 (rel.grow act.1).1, FrameStep.reservedGrow allocated.2 fun z => (rel.grow z).2⟩
  have first : Quiet act made.trace n1.trace := by
    by_cases mine : from_ = .strand s
    · subst mine
      exact (row_unbound (R := w.realized src env start received) reached s (calls_bind_none calls row.row) act).trans
        (control_after (R := w.realized src env start received) reached run row.row step allocated)
    · refine source_quiet (R := w.realized src env start received) reached step allocated fun t st' f from' run' done' own' => ?_
      obtain ⟨_, live', found', _, _, rest, frames'⟩ := run'
      refine mine ?_
      rw [from', ← on, ← own']
      congr 1
      refine ((ExitHistory.frame_ids reached live' (List.mem_of_find?_eq_some found') f ?_).trans
        (ExitOthers.strand_id found')).symm
      rw [frames']
      exact List.mem_cons_self
  have rest := waiting_quiet (R := w.realized src env start received) good on allocated1 later n exn sub1
    fun x rest sub' size f own' ready => row.last x rest ((sub'.trans (List.suffix_cons _ _)).trans before)
      (by simp only [List.length_cons] at size; omega) f
      ((plain x rest ((sub'.trans (List.suffix_cons _ _)).trans within) f ready).trans own') ready
  exact ⟨first.trans rest.1, allocated⟩

end Source

end WaysKept
end Kernel
