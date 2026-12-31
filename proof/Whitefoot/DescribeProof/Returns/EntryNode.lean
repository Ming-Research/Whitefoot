module

public import Whitefoot.CallProof.Climb
public import Whitefoot.DescribeProof.EntryArguments
public import Whitefoot.DescribeProof.Returns.Listed
public import Whitefoot.DescribeProof.Returns.Selection
public import Whitefoot.OwnProofs.ExitOthers

/-!
# What a called function's first node reads

The arguments' comparison already reads the callee's regions at the node it begins in
(`entry_node`), with the entry frame's list of parameters. A return reads the same
arguments under the entry copies' bindings. The bindings do not matter to the reading.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof

/-- One frame of a machine runs an activation. -/
theorem running_same {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {s s' : StrandId}
    {st st' : Strand P} {f f' : Frame P} (run : RunningFrame c env m s st f)
    (run' : RunningFrame c env m s' st' f') (same : f.act = f'.act) : f = f' := by
  have W := FrameReach.struct_reaches run.1
  obtain ⟨_, _, look, _, _, rest, frames⟩ := run
  obtain ⟨_, _, look', _, _, rest', frames'⟩ := run'
  have own : f.act ∈ FrameReach.owned st := List.mem_append_left _ (CallProof.head_framed frames)
  have own' : f'.act ∈ FrameReach.owned st' := List.mem_append_left _ (CallProof.head_framed frames')
  have ids := (W.apart st (List.mem_of_find?_eq_some look) st' (List.mem_of_find?_eq_some look') _ own).1 _ own'
    (congrArg Prod.fst same)
  rw [ExitOthers.strand_id look, ExitOthers.strand_id look'] at ids
  subst ids
  obtain rfl := Option.some.inj (look.symm.trans look')
  exact (List.cons.inj (frames.symm.trans frames')).1

/-- The first node of a function of the source that a row entered reads each parameter's
regions as the state does, with the arguments the row passed. The row is a call or a
self transfer, whose releases may separate it from this node. -/
theorem passed_readings {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {made next recent : Machine SourcePt}
    {earlier history : List (Machine SourcePt)} {s : StrandId} {g f : Frame SourcePt}
    {strand y : Strand SourcePt} {store : Store} {events : List RowEvent} {ctl : Control SourcePt}
    {passed : List (String × Held)} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    {fn : SourceFn} {sig : EntrySig (R.setting src)}
    (passes : RowsPassArguments) (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (firstSo : DescribedSoFar (R := R) src env start received next (recent :: history))
    (handed : EntryRows.Passed R src made earlier s g strand store events ctl fn passed st before info inputs a1 args)
    (gives : ArgumentsPassed R src st before info (R.reading src made earlier s g) inputs store (entryOf fn) passed
      a1 args)
    (run : RunningFrame (R.started src start received) env next s y f) (at_ : f.point = entryOf fn)
    (distinct : (passed.map (·.1)).Nodup) (bound : EntryRows.Received next store f.act passed)
    (arrives : Reader.Arrives (next :: recent :: history) s f) (first : R.lastPoint src (recent :: history) s f = none)
    (entrySig : (R.stateParams src).entry fn = some sig) :
    letI := R.bodyTypes src
    EntryReadings (R.started src start received) env (R.functions src) (w.realization src) next f.act sig
      (parameters f.act info passed) := by
  letI := R.bodyTypes src
  have ready := ClauseReads.ready_of_running run
  obtain ⟨v, hv, cov⟩ := handed.covers
  have values := return_args f.act distinct (handed.toPassedTo.arguments hv cov)
  obtain ⟨arrived, _⟩ := EntryRows.passed_arrived (h.lands free firstSo.execution) firstSo.execution bound
    handed.toPassedTo gives ready arrives first
    (EntryRows.source_signed h.accepts h.reads handed.mem entrySig handed.given handed.callee)
    hv cov values (at_entry (info := info) (passed := passed) f.act).2
  have roots := entry_roots (EntryRows.entered_signature h.accepts h.reads handed.mem entrySig handed.given handed.callee)
    values arrived
  obtain ⟨i, j, body, b', v', n', o, K, rt, each⟩ := EntryArguments.entry_node passes covered formed typed others rows
    ways references h free firstSo ready arrives first handed.mem at_ entrySig
  intro s' y' fr gn i' gf gb run' same node
  obtain rfl : fr = f := running_same run' run same
  have site := h.runs.1 fr.point i j K.node
  obtain ⟨hf, hb, hn, ho⟩ := ViewsProof.viewAt_some K.view
  cases Option.some.inj (node.site.symm.trans site)
  obtain rfl := Option.some.inj (node.fn.symm.trans hf)
  subst ho
  refine ⟨by have l := K.lawful; rw [← K.cells] at l; exact l, rt, fun ref d known => ?_⟩
  obtain ⟨e, ty, t, u, x, found, refers, E⟩ := each ref d known
  rw [roots] at found E
  rw [index_rebind] at E
  rw [List.find?_map] at found
  obtain ⟨a, given, rfl⟩ := Option.map_eq_some_iff.mp found
  exact ⟨a, ty, t, u, x, given, refers, E⟩

/-- `passed_readings` where a call is the row. -/
theorem entry_readings {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {m made n next : Machine SourcePt}
    {prior earlier later : List (Machine SourcePt)} {s : StrandId} {act : ActId} {g k f : Frame SourcePt}
    {strand y : Strand SourcePt} {store : Store} {events : List RowEvent}
    {entry resume : SourcePt} {passed : List (String × Held)} {dests : List Place}
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)} {inputs args : SValuation → Prop} {a1 : ArrivalAt (R.setting src)}
    {fn : SourceFn} {sig : EntrySig (R.setting src)}
    (passes : RowsPassArguments) (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    (at_ : ArgumentsAt R src made earlier s g q before info after st inputs a1 args)
    (given : ArgumentsGiven R src made s g st before info (R.reading src made earlier s g) inputs store events
      (.call entry passed dests resume) a1 args)
    (ended : (n :: later) <:+ prior)
    (actual : CallInterval R src env start received s made earlier strand store entry passed n later k next y f)
    (mem : fn ∈ (R.source src).fns) (point : entry = entryOf fn) (callee : info.callee = fn.name)
    (entrySig : (R.stateParams src).entry fn = some sig) :
    letI := R.bodyTypes src
    EntryReadings (R.started src start received) env (R.functions src) (w.realization src) next f.act sig
      (parameters f.act info passed) := by
  letI := R.bodyTypes src
  subst point
  have atMade := soFar_before so row.before
  obtain ⟨declared, owed, gives, well, folds, someValue⟩ := continuation_arguments h covered free so
    (passes covered formed typed others rows R w permits src env start received h free made earlier atMade)
    row at_ given
  have firstSo := soFar_before so (actual.prefixOfReturn.trans ended)
  have ready := ClauseReads.ready_of_running actual.running
  obtain ⟨arrives, first⟩ := EntryRows.fresh_arrival h free firstSo.execution ready actual.fresh
  have handed : EntryRows.Passed R src made earlier s g strand store events (.call (entryOf fn) passed dests resume)
      fn passed st before info inputs a1 args :=
    ⟨⟨row.ready, row.running, row.row, .inl ⟨dests, resume, rfl⟩, .inl ⟨fn, mem, rfl, callee.symm⟩,
      at_.state, at_.traced, owed, declared, given, well, folds, someValue⟩, mem, callee⟩
  exact passed_readings passes covered formed typed others rows ways references h free firstSo handed gives
    actual.running actual.point actual.bound.distinct actual.bound.received arrives first entrySig

end Kernel.DescribeProof.Returns
