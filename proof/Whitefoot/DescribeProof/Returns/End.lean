module

public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.DescribeProof.CallPath
public import Whitefoot.DescribeProof.Since
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.FrameLevels
public import Whitefoot.DescribeProof.Returns.Turns
public import Whitefoot.DescribeProof.ClauseReads.PassedReferences
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.CallWrites

/-!
# Finding the row that returned to a caller

Track the saved frame, including its resume point, below the running
frame. A pop exposing that frame makes it ready at once. Hence the last
step before the caller's next arrival executed the returning row, even
if other strands took steps while that row was ready.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open ReadyArrivalsProof Others Strands

section Stack

variable {P C Ty : Type} {s : StrandId} {m n : Machine P} {saved : Frame P}

def Suspended (m : Machine P) (s : StrandId) (saved : Frame P) : Prop :=
  ∃ st f fs, m.strand? s = some st ∧ st.frames = f :: fs ∧ saved ∈ fs

variable [Code C P] {R : Realized C P Ty}

theorem Suspended.not_ready {c : C} {env : Env} (wait : Suspended m s saved)
    (reach : Reaches c env (Machine.start c) m)
    {f : Frame P} (ready : Ready m s f) (same : f.act = saved.act) : False := by
  obtain ⟨x, g, fs, look, frames, mem⟩ := wait
  obtain ⟨_, y, found, _, _, _, gs, top⟩ := ready
  obtain rfl := Option.some.inj (look.symm.trans found)
  obtain ⟨headEq, tailEq⟩ := List.cons.inj (top.symm.trans frames)
  subst g fs
  have shape : FrameReach.keys x = FrameReach.key f :: gs.map FrameReach.key := by
    rw [FrameReach.keys, top, List.map_cons]
  apply running_apart (FrameReach.struct_reaches reach) (List.mem_of_find?_eq_some look) shape
  exact List.mem_map.mpr ⟨FrameReach.key saved, List.mem_map.mpr ⟨_, mem, rfl⟩, same.symm⟩

/-- The pop that exposes the waiting frame has no release or other
pending work between the return and the caller's next row. -/
private theorem popped {st : Strand P} {k : Frame P} {rest : List (Frame P)} {rs : List Owned}
    {store : Store} {events : List RowEvent}
    (step : stepBy R.code R.env m s = some n) (live : n.ended = none)
    (look : m.strand? s = some st) (due : st.pending = []) (mode : st.mode = .run)
    (stack : st.frames = k :: saved :: rest) (ran : R.result m st k = .ok store events (.ret rs)) :
    Ready m s k ∧ Ready n s saved := by
  obtain ⟨_, _, raw, _⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨going, ⟨x, hx, active⟩, _⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (look.symm.trans hx)
  obtain ⟨stamp, windows, _, _, control, rfl⟩ := ReplaySteps.rowNextOfWith step look due mode stack ran
  obtain ⟨y, wrote, rfl, _, _⟩ := applyControl_ret_cons control
  have strands : y.strands = m.strands := by
    rw [writePairs_strands wrote, Machine.dropActivation_strands, Machine.emit_strands,
      ReplaySteps.stamped_strands]
  refine ⟨⟨going, st, look, active, due, mode, _, stack⟩, live,
    { st with steps := st.steps + 1, windows, frames := saved :: rest }, ?_, active, due, mode, rest, rfl⟩
  rw [ExitOthers.commit_strand?]
  have sid : st.id = s := ExitOthers.strand_id look
  refine FrameStep.strand?_setStrand_self y (y := st) sid ?_
  unfold Machine.strand?
  rw [strands]
  exact look

variable [DecidableEq Ty]

theorem Suspended.step {from_ : StepSource} (wait : Suspended m s saved)
    (reach : R.run.Reached m) (run : R.run.AgreedRun m) (next : R.run.Reached n)

    (step : stepAt R.code R.env m from_ = some n) (live : n.ended = none) :
    Suspended n s saved ∨
      Ready n s saved ∧ stepBy R.code R.env m s = some n ∧
      ∃ st k rest store events rs, Ready m s k ∧ m.strand? s = some st ∧
        st.frames = k :: saved :: rest ∧ R.result m st k = .ok store events (.ret rs) := by
  obtain ⟨st, f, fs, look, frames, mem⟩ := wait
  by_cases host : from_ = .host s
  · subst from_
    obtain ⟨x, k, d, ws, p, _, found, _, _, _, _, strands⟩ := HostCalls.produced_strands step
    obtain rfl := Option.some.inj (look.symm.trans found)
    left
    refine ⟨{ st with mode := .host k d ws p (some (R.env.inputs.hostOutcome st.origin k)) }, f, fs, ?_, frames, mem⟩
    show strandAt n.strands _ = _
    rw [strands]
    exact strandAt_setL_self look rfl
  by_cases own : from_ = .strand s
  · subst from_
    have taken : R.run.StepFrom m s st n :=
      ⟨reach, run.agree, look, step, run.share, run, next.edge reach.2.2.1 (src := .strand s) step, step⟩
    obtain ⟨z, found, moved⟩ := CallWrites.own_move taken
    cases moved with
    | same kept => exact .inl ⟨z, f, fs, found, kept.trans frames, mem⟩
    | top was now =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (was.symm.trans frames)
      exact .inl ⟨z, _, _, found, now, mem⟩
    | push _ _ was _ now =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj (was.symm.trans frames)
      exact .inl ⟨z, _, _, found, now, List.mem_cons_of_mem _ mem⟩
    | @pop k cs _ _ _ due mode ran was now =>
      obtain ⟨eq, restEq⟩ := List.cons.inj (was.symm.trans frames)
      subst k
      rw [restEq] at now
      cases fs with
      | nil => cases mem
      | cons b rest =>
        rcases List.mem_cons.mp mem with rfl | deeper
        · obtain ⟨before, after⟩ := popped (R := R) step live look due mode frames ran
          exact .inr ⟨after, step, st, f, rest, _, _, _, before, look, frames, ran⟩
        · exact .inl ⟨z, b, rest, found, now, deeper⟩
  · exact .inl ⟨st, f, fs, (record_kept reach look own host step live).trans look, frames, mem⟩

private theorem suspended_since
    (good : ∀ y, Reaches R.code R.env (Machine.start R.code) y → R.run.Reached y ∧ R.run.AgreedRun y)
    {x : Machine P} {past : List (Machine P)} (first : Suspended x s saved) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: past) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ (y :: before) → past.length < rest.length → ¬ Ready n s saved) →
      Suspended y s saved := by
  intro before
  induction before with
  | nil =>
    intro y _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact first
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons z before ih =>
    intro y ex sub live quiet
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · obtain ⟨rfl, _⟩ := List.cons.inj eq
      exact first
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    have wait := ih z older sub (running_of_stepAt step)
      fun n rest suffix => quiet n rest (suffix.trans (List.suffix_cons _ _))
    obtain ⟨reach, run⟩ := good z (newest_reached older)
    refine (wait.step reach run (good y (newest_reached ex)).1 step live).resolve_right fun ret =>
      quiet y _ (List.suffix_refl _) ?_ ret.1
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega

end Stack

section Source

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed} {m made : Machine SourcePt}
  {prior earlier : List (Machine SourcePt)} {s : StrandId} {f g : Frame SourcePt}
  {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
  {entry resume : SourcePt} {given : List (String × Held)} {dests : List Place}

/-- A return to this caller cannot have a successor still in the prefix.
The strand would either remain at its last ready frame or expose the caller
before the caller's next arrival. -/
private theorem last_return (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {act : ActId} (row : CallRow R src prior s act made earlier g strand store events (.call entry given dests resume))
    {n atEnd : Machine SourcePt} {later : List (Machine SourcePt)} {under : Strand SourcePt}
    {k below : Frame SourcePt} {rest : List (Frame SourcePt)} {rs : List Owned}
    (ret : FrameReturns R src prior s under n later k rs atEnd)
    (lt : earlier.length < later.length) (stack : under.frames = k :: below :: rest)
    (caller : below.act = g.act) : n :: later = prior := by
  by_cases size : prior.length ≤ (n :: later).length
  · exact ret.before.eq_of_length_le size
  have sub := ret.before.trans (List.suffix_cons m prior)
  obtain ⟨x, next, from_, step⟩ := next_machine _ n later so.execution sub (by
    simp only [List.length_cons] at size ⊢
    omega)
  have past : (x :: n :: later) <:+ prior := by
    rcases List.suffix_cons_iff.mp next with eq | suffix
    · exact (size (Nat.le_of_eq (congrArg List.length (List.cons.inj eq).2.symm))).elim
    · exact suffix
  have live : x.ended = none := by
    obtain ⟨_, _, _, move⟩ := next_machine _ x (n :: later) so.execution next (by
      have := past.length_le
      simp only [List.length_cons] at this ⊢
      omega)
    exact running_of_stepAt move
  have changed : ¬ x.strand? s = n.strand? s := by
    intro same
    obtain ⟨_, y, found, ready⟩ := ret.ready
    have stays : (FrameSlot.mk s under.frames.tail.length k.act).Through (n :: later) (x :: n :: later) := by
      rw [stack, List.tail_cons]
      refine ⟨List.suffix_cons _ _, fun u l left right => ?_⟩
      rcases List.suffix_cons_iff.mp right with eq | old
      · cases eq
        exact FrameSlot.at_top (same.trans ret.running) stack
      · cases old.eq_of_length_le left.length_le
        exact FrameSlot.at_top ret.running stack
    exact ret.last x _ past (Nat.lt_succ_self _) stays ⟨live, y, same.trans found, ready⟩
  have own := FrameLevels.own_step (newest_reached (soFar_before so ret.before).execution) ret.ready step live changed
  obtain ⟨_, y, found, _, due, mode, _⟩ := ret.ready
  obtain rfl := Option.some.inj (ret.running.symm.trans found)
  obtain ⟨_, _, ran, _⟩ := ret.row
  have exposed := (popped (R := w.realized src env start received) own live ret.running due mode stack ran).2
  exact False.elim (row.last x _ past (Nat.lt_trans lt (Nat.lt_succ_self _)) below
    ((read_ready (h.lands free (soFar_before so past).execution) exposed).trans
      (caller.trans ((read_ready (h.lands free (soFar_before so row.before).execution) row.ready).symm.trans row.own)))
    exposed)

/-- Two witnesses for the same call agree on the returning frame, results
and machine after its row, before the result destinations are filled. -/
theorem ending_unique (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    {act : ActId} (row : CallRow R src prior s act made earlier g strand store events (.call entry given dests resume))
    {k k' : Frame SourcePt} {rs rs' : List Owned} {a b : Machine SourcePt}
    (first : CalleeEnds R src prior s g.act earlier k rs a)
    (second : CalleeEnds R src prior s g.act earlier k' rs' b) : k = k' ∧ rs = rs' ∧ a = b := by
  obtain ⟨u, n, later, _, _, ret, lt, stack, caller⟩ := first.returns
  obtain ⟨v, n', later', _, _, ret', lt', stack', caller'⟩ := second.returns
  have same := (last_return h free so row ret lt stack caller).trans
    (last_return h free so row ret' lt' stack' caller').symm
  obtain rfl := (List.cons.inj same).1
  obtain rfl := Option.some.inj (ret.running.symm.trans ret'.running)
  obtain rfl := (List.cons.inj (stack.symm.trans stack')).1
  obtain ⟨_, _, ran, rfl⟩ := ret.row
  obtain ⟨_, _, ran', rfl⟩ := ret'.row
  cases ran.symm.trans ran'
  exact ⟨rfl, rfl, rfl⟩

/-- The call must have run. Delaying it by a step would leave the same
frame ready again before the arrival. -/
private theorem suspended_first (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume)) :
    ∃ x, (x :: made :: earlier) <:+ (m :: prior) ∧ Suspended x s { g with point := resume } := by
  obtain ⟨x, from_, sub, step, live, changed⟩ :=
    left_changed ex ⟨row.before, row.ready, row.own, row.last⟩ (arrives_any arrives) ready.1
  have reach := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have mine : from_ = .strand s := by
    apply Classical.byContradiction
    intro other
    have away := not_supplied (R := (w.realized src env start received).run) row.running (ready_away row.ready row.running) step
    exact changed (record_kept (R := (w.realized src env start received).run)
      (h.runsAt free reach).source row.running other away step live)
  subst from_
  obtain ⟨_, st, found, _, due, mode, callers, frames⟩ := id row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  obtain ⟨_, _, control, rfl⟩ := ReplaySteps.rowNextOfPlain (c := R.started src start received) step row.running due
    mode frames row.row rfl
  have kept := Strands.call_strands control
  let k : Frame SourcePt :=
    { point := entry, act := (g.origin, ((ReplaySteps.rowMachine made strand.id store events).counts g.origin).acts),
      dests, origin := g.origin }
  refine ⟨_, sub, { strand with steps := strand.steps + 1, frames := k :: { g with point := resume } :: callers },
    k, _, ?_, rfl, List.mem_cons_self⟩
  rw [ExitOthers.commit_strand?]
  unfold Machine.strand?
  rw [kept, ReplaySteps.rowMachine_strands]
  exact strandAt_setL_self row.running rfl

/-- Find the callee's actual return. Its machine is the immediate
predecessor of the caller's arrival. `atEnd` includes the last row's
events and precedes the writes of the results by its control. -/
theorem callee_ends (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume)) :
    ∃ n later under k rest store' events' rs, prior = n :: later ∧
      stepBy (R.started src start received) env n s = some m ∧ n.strand? s = some under ∧
      under.frames = k :: { g with point := resume } :: rest ∧
      execRow under.reach (Code.rowAt (R.code src) k.point k.act) n.store [] = .ok store' events' (.ret rs) ∧
      earlier.length < later.length ∧
      FrameReturns R src prior s under n later k rs (n.afterRow s store' events') := by
  let saved := { g with point := resume }
  have good : ∀ y, Reaches (R.started src start received) env (Machine.start (R.started src start received)) y →
      (w.realized src env start received).run.Reached y ∧ (w.realized src env start received).run.AgreedRun y :=
    fun _ reach => (h.runsAt free reach).owned
  have reach := newest_reached ex
  have origin := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons m prior)))
  have own : saved.act = f.readAct := (read_ready (h.runsAt free origin).toLandsAt row.ready).symm.trans row.own
  have back : f.act = saved.act := (read_ready (h.runsAt free reach).toLandsAt ready).symm.trans own.symm
  obtain ⟨x, sub, first⟩ := suspended_first h free ex ready arrives row
  have before : (x :: made :: earlier) <:+ prior := by
    rcases List.suffix_cons_iff.mp sub with eq | sub
    · have same := (List.cons.inj eq).1
      subst x
      exact (first.not_ready reach ready back).elim
    · exact sub
  cases prior with
  | nil => exact absurd (List.suffix_nil.mp before) (List.cons_ne_nil _ _)
  | cons n later =>
    obtain ⟨⟨_, step⟩, older⟩ := execution_tail ex
    have lt : earlier.length < later.length := by
      have := before.length_le
      simp only [List.length_cons] at this
      omega
    have wait : Suspended n s saved := by
      refine suspended_since (R := w.realized src env start received) good first later n older before
        (running_of_stepAt step) ?_
      intro y rest sub' size there
      have reached := newest_reached (execution_suffix _ y rest older sub')
      exact row.last y rest sub' (Nat.lt_trans (Nat.lt_succ_self _) size) _
        ((read_ready (h.runsAt free reached).toLandsAt there).trans own) there
    obtain ⟨reached, run⟩ := good n (newest_reached older)
    rcases wait.step reached run (good m reach).1 step ready.1 with still |
        ⟨_, taken, under, k, rest, store', events', rs, atRow, found, frames, ran⟩
    · exact (still.not_ready reach ready back).elim
    refine ⟨n, later, under, k, rest, store', events', rs, rfl, taken, found, frames, ran, lt, ?_⟩
    refine { before := List.suffix_refl _, ready := atRow, last := ?_, running := found, row := ⟨_, _, ran, rfl⟩ }
    intro y past sub' later' _ _
    have le := sub'.length_le
    simp only [List.length_cons] at le
    omega

/-- The machine after a frame's last row is the one its return leaves, whatever
strands run besides, where one follows it before `m`. -/
theorem return_step (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    {n : Machine SourcePt} {later : List (Machine SourcePt)} {under : Strand SourcePt} {k : Frame SourcePt}
    {rs : List Owned} {atEnd : Machine SourcePt} (ret : FrameReturns R src prior s under n later k rs atEnd)
    (followed : later.length + 1 < prior.length) :
    ∃ x, (x :: n :: later) <:+ prior ∧ x.ended = none ∧
      stepBy (R.started src start received) env n s = some x := by
  cases prior with
  | nil => simp at followed
  | cons z rest =>
    have older := (execution_tail ex).2
    obtain ⟨x, sub, from_, step⟩ := next_machine _ n later older ret.before followed
    have live : x.ended = none := by
      have size : (n :: later).length + 1 < (m :: z :: rest).length := by
        simp only [List.length_cons] at followed ⊢
        omega
      obtain ⟨_, _, _, step'⟩ := next_machine _ x (n :: later) ex (sub.trans (List.suffix_cons _ _)) size
      exact running_of_stepAt step'
    have reach := newest_reached (execution_suffix _ n later older ret.before)
    have mine : from_ = .strand s := by
      apply Classical.byContradiction
      intro other
      have away := not_supplied (R := (w.realized src env start received).run) ret.running
        (ready_away ret.ready ret.running) step
      have same := record_kept (R := (w.realized src env start received).run)
        (h.runsAt free reach).source ret.running other away step live
      obtain ⟨_, st, found, active, due, mode, rest, stack⟩ := ret.ready
      obtain rfl := Option.some.inj (ret.running.symm.trans found)
      have stays : (FrameSlot.mk s under.frames.tail.length k.act).Through (n :: later) (x :: n :: later) := by
        rw [stack, List.tail_cons]
        refine ⟨List.suffix_cons _ _, fun u l left right => ?_⟩
        rcases List.suffix_cons_iff.mp right with eq | old
        · cases eq
          exact FrameSlot.at_top (same.trans found) stack
        · cases old.eq_of_length_le left.length_le
          exact FrameSlot.at_top found stack
      exact ret.last x (n :: later) sub (Nat.lt_succ_self _) stays
        ⟨live, under, same.trans found, active, due, mode, rest, stack⟩
    subst from_
    exact ⟨x, sub, live, step⟩

/-- The return of a called frame is the last machine before its caller's
arrival: a later one would have shown the caller ready before. -/
theorem returned_step (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume))
    {n : Machine SourcePt} {later : List (Machine SourcePt)} {under : Strand SourcePt} {k below : Frame SourcePt}
    {callers : List (Frame SourcePt)} {rs : List Owned} {atEnd : Machine SourcePt}
    (ret : FrameReturns R src prior s under n later k rs atEnd) (after : earlier.length < later.length)
    (frames : under.frames = k :: below :: callers) (waits : below.act = g.act) :
    (m :: n :: later) <:+ (m :: prior) ∧ stepBy (R.started src start received) env n s = some m := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, finish, _⟩ := callee_ends h free ex ready arrives row
  rcases List.suffix_cons_iff.mp ret.before with eq | shorter
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ⟨List.suffix_refl _, finish⟩
  exfalso
  have size := shorter.length_le
  simp only [List.length_cons] at size
  obtain ⟨x, sub, live, step⟩ := return_step h free ex ret (by simp only [List.length_cons]; omega)
  obtain ⟨_, st, found, _, pending, mode, _⟩ := ret.ready
  obtain rfl := Option.some.inj (ret.running.symm.trans found)
  obtain ⟨_, _, ran, _⟩ := ret.row
  have back := (popped (R := w.realized src env start received) step live ret.running pending mode frames ran).2
  have lands := (h.runsAt free (newest_reached (execution_suffix _ x _ (execution_tail ex).2 sub))).toLandsAt
  have origin := newest_reached (execution_suffix _ made earlier ex (row.before.trans (List.suffix_cons _ _)))
  refine row.last x _ sub (by simp only [List.length_cons]; omega) below ?_ back
  exact (read_ready lands back).trans (waits.trans
    ((read_ready (h.runsAt free origin).toLandsAt row.ready).symm.trans row.own))

/-- Both the store read by the return clauses and the last turn used
for the frame proof come from the same step. The step that writes back
to the caller is outside the interval of the callee's own writes. -/
theorem returning_turns (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (ready : Ready m s f) (arrives : Reader.Arrives (m :: prior) s f)
    (row : CallRow R src prior s f.readAct made earlier g strand store events (.call entry given dests resume)) :
    let ms := turn m prior
    ∃ n later under k out evs rs, prior = n :: later ∧
      CalleeEnds R src prior s g.act earlier k rs (n.afterRow s out evs) ∧
      (n.afterRow s out evs).strand? s = some under ∧
      RunTo (R.started src start received) env ms prior.length ∧
      ms earlier.length = made ∧ ms later.length = n ∧ ms prior.length = m ∧
      earlier.length < later.length ∧ later.length < prior.length ∧
      stepBy (R.started src start received) env made s = some (ms (earlier.length + 1)) ∧
      ReachesAbove (R.started src start received) env s strand.frames.length (ms (earlier.length + 1)) n ∧
      (∀ i, earlier.length + 1 < i → i ≤ later.length → FrameReach.Deep (ms i) s strand.frames.length) ∧
      RunningFrame (R.started src start received) env n s under k ∧
      (∃ below rest, under.frames = k :: below :: rest ∧ below.act = g.act) ∧
      stepBy (R.started src start received) env n s = some (ms (later.length + 1)) ∧
      execRow under.reach (Code.rowAt (R.code src) k.point k.act) n.store [] = .ok out evs (.ret rs) := by
  obtain ⟨n, later, under, k, rest, out, evs, rs, past, step, found, frames, ran, lt, ret⟩ :=
    callee_ends h free so.execution ready arrives row
  have same : ∀ y l, (y :: l) <:+ prior → ∀ g' : Frame SourcePt, Ready y s g' → g'.act = g.act →
      g'.readAct = g.readAct := by
    intro y l there g' now eq
    rw [read_ready (h.lands free (soFar_before so there).execution) now,
      read_ready (h.lands free (soFar_before so row.before).execution) row.ready, eq]
  obtain ⟨run, first, last, finish, bound, _, call, path, deep⟩ :=
    call_turns so.execution row ret lt frames rfl same
  refine ⟨n, later, under, k, out, evs, rs, past,
    ⟨⟨under, n, later, { g with point := resume }, rest, ret, lt, frames, rfl⟩⟩,
    ?_, run, first, last, finish, lt, bound, call, path, deep, ?_, ⟨_, rest, frames, rfl⟩, ?_, ran⟩
  · rw [ExitOthers.afterRow_strand?, found]
  · obtain ⟨alive, y, hy, _, pending, mode, tail⟩ := ret.ready
    obtain rfl := Option.some.inj (found.symm.trans hy)
    exact ⟨newest_reached (soFar_before so ret.before).execution, alive, found, pending, mode, tail⟩
  · have size : later.length + 1 = prior.length := congrArg List.length past.symm
    rw [size, finish]
    exact step

end Source

end Kernel.DescribeProof.Returns
