module

public import Whitefoot.ConcurrencyProof.PlainPoints
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.DescribeStatements.Premises
public import Whitefoot.OwnProofs.CountedRuns
public import Whitefoot.SafetyProof.Contexts

/-!
# What an executed prefix gives the description of its newest machine

The premises of a description are of two kinds.

- `StaticPremises` is what the source, its acceptance, the trusted base and the
  agreement of the chapters' views give. None of it speaks of an execution.
- `LandsAt m` adds what the steps that lead to `m` give (`Realized.Landed`):
  chapter 7's results hold at each machine stepped from before `m`, as at a source
  (`Realized.Reached`), and of `m` itself only the arrival is known, and nothing of
  the row it would execute, of that row's answers or of what the row reads.
- `RunsAt m` adds that the row of `m` was executed as its node has it. A machine
  before one that lands is of this kind (`LandsAt.before`).

`LandsAt.launchFree` says that no executed row began an overlap site. It follows
from the arrival (`launchFree_of_arrived`): chapter 7's results are read here over
the machine's own steps (`Realized.run`), and a row of that run that begins a site
realizes no node (`launchFreeAt_of_rows`), whether or not the members then overlap.
So these premises hold up to and including the first machine at which a site would
be launched and of no machine after it (`arrived_no_launch`). Chapter 7 speaks of
members run in order as well (`MemberConclusions.lean`); #2253 describes them here.

The old premises give the new ones at every reachable machine
(`DescribePremises.runsAt`).
-/

@[expose] public section


namespace Kernel

open DescribeProof ReadyArrivalsProof Realized

variable {R : Reader}

/-- What `OwnershipPremises` says of the source and its views alone. -/
structure StaticOwnership (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed) :
    Prop where
  views : letI := R.bodyTypes src; ViewPremises (R.cells src) (R.answers src) (R.bodies src) (R.functions src)
    (R.nodeStates src) w.views
  constants : constantsHeld (R.cells src) (R.bodies src)
    (Machine.start (R.started src start received) : Machine SourcePt).store = true
  named : programPlacesNamed (R.cells src) (R.answers src) (R.bodies src) = true
  invariantReads : InvariantReadsListed (R.symbolic src) (R.stateAt src) (R.source src).fns w.nodeOf (R.bodies src)
  states : readOnlyStatesKept (R.cells src) (R.answers src) (R.bodies src) = true
  waits : ∃ waits, WaitsFormed waits (R.bodies src)

/-- What `ContextPremises` says of the reader's sites and names. -/
structure StaticContexts (R : Reader) (src : SourceProgram) : Prop where
  sites : SitesFormed (R.code src)
  names : ReaderNames (R.code src).base.params (R.code src).base.source

/-- What `RowPremises` says of the typing's table of references and of the reasons and
answers the reader supplies. -/
structure StaticRows (w : Witness R) (src : SourceProgram) (start : EntryStart) (received : start.Formed) : Prop where
  references : referencesFormed (R.bodies src) w.types.runs
    (Code.entryStart (P := SourcePt) (R.started src start received)).args = true
  parameterRuns : ParameterRunsRead w src
  texts : ReaderTexts (R.code src).base.params (R.code src).base.source
  once : (R.typing src).SettlesAsRows (R.code src).base.params (R.code src).base.source

/-- The part of `DescribePremises` that speaks of no execution, under the same
names. -/
structure StaticPremises (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) : Prop where
  accepts : R.Accepts src
  reads : R.Reads src
  types : TypesMatch (R.stateParams src) (R.cells src) (R.ownType src)
  bindings : ∀ f ∈ (R.source src).fns, ∀ (p : SourcePt) (k n : Nat) (b : Body R.BodyTy),
    p.fn = f.name → w.nodeOf.node p = some (k, n) → (R.bodies src)[k]? = some b →
      BindingsMatch (R.params src) (R.stateParams src) (R.source src) (R.ownType src) f b
  started : StartedStatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
    (R.startOf src start).store start w.nodeOf.object
  creationSites : CreationSitesRead w src env start received
  placed : PointsPlaced w src
  created : ∀ (p : SourcePt) (acts : List (Act (R.setting src))) (x : String) (st : State (R.setting src))
    (k n : Nat) (b : Body R.BodyTy) (node : Node R.BodyTy),
    (SPt.of p, acts, x) ∈ (R.symbolic src).objects → R.stateAt src (SPt.of p) = some st →
      w.nodeOf.node p = some (k, n) → (R.bodies src)[k]? = some b → b.nodes[n]? = some node →
      CreationTypesAgree (R.ownType src) (st.applyAll acts) x node
  constantsSeen : ∀ p st acts pre post, (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src) →
    acts = pre ++ post → ConstantsVisible (st.applyAll pre)
  base : R.TrustedBase permits src env start
  laws : StateLaws (R.setting src)
  sound : DerivesSound (R.setting src) (R.derives src)
  validity : ReadsTrace (R.setting src) (R.history src)
  ownership : StaticOwnership w src start received
  contexts : StaticContexts R src
  rows : StaticRows w src start received
  callsRead : letI := R.bodyTypes src; ∃ tyOf : R.BodyTy → (R.setting src).Ty,
    CallReading (R.source src) (R.stateParams src) tyOf (R.functions src)
  suppliedRead : SuppliedReading w src env start received
  paths : letI := R.bodyTypes src; PathsResolveByStep (R.functions src) (w.realization src)
  summaries : letI := R.bodyTypes src; ∀ f ∈ R.functions src, f.boundary.NamesNoSummary
  callees : CalleesNamed w src
  typed : ∀ (t : (R.setting src).Ty) (s : R.BodyTy), R.ownType src t = some s →
    ∀ u, (R.setting src).typed u t = fitsTy (R.cells src) s u
  entryReads : EntryReadsApart w src start received
  writes : WriteActsListed ((R.symbolic src).transfers (R.derives src)) w.nodeOf.node (R.bodies src)
    (writtenPaths (R.functions src) (R.nodeStates src) w.views)
  tableOperands : TableOperandsListed ((R.symbolic src).calls (R.derives src))
  tablePaths : TablePathsListed ((R.symbolic src).calls (R.derives src)) (R.source src).fns w.nodeOf.node
    (R.functions src) (R.nodeStates src) w.views
  callWrites : CallWritesListed ((R.symbolic src).calls (R.derives src)) w.nodeOf.node
    (contributedPaths (R.functions src) (R.nodeStates src) w.views)
  regions : letI := R.bodyTypes src
    RegionReads.RegionsListed (R.setting src) (R.cells src) ((R.symbolic src).transfers (R.derives src)) w.nodeOf.node
      (R.bodies src) (R.functions src) (R.nodeStates src) w.views
  ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src))
  parts : PartReadsListed (R.derives src) ((R.symbolic src).transfers (R.derives src))
  entries : letI := R.bodyTypes src
    RegionReads.EntryRegionsListed (R.setting src) (R.cells src)
      ((R.source src).fns.filterMap fun g => ((R.stateParams src).entry g).map fun sig => (entryOf g, sig))
      w.nodeOf.node (R.bodies src) (R.functions src) (R.nodeStates src) w.views
  runs : RunsAgree w.views w.nodeOf (w.realization src) w.ownVal
  declarations : DeclarationsAgree R src

variable {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

theorem StaticPremises.static (h : StaticPremises w permits src env start received) :
    StaticPremises w permits src env start received := h

theorem DescribePremises.static (h : DescribePremises w permits src env start received) :
    StaticPremises w permits src env start received where
  accepts := h.accepts
  reads := h.reads
  types := h.types
  bindings := h.bindings
  started := h.started
  creationSites := h.creationSites
  placed := h.placed
  created := h.created
  constantsSeen := h.constantsSeen
  base := h.base
  laws := h.laws
  sound := h.sound
  validity := h.validity
  ownership := ⟨h.ownership.views, h.ownership.constants, h.ownership.named, h.ownership.invariantReads,
    h.ownership.states, h.ownership.waits⟩
  contexts := ⟨h.contexts.sites, h.contexts.names⟩
  rows := ⟨h.rows.references, h.rows.parameterRuns, h.rows.texts, h.rows.once⟩
  callsRead := h.callsRead
  suppliedRead := h.suppliedRead
  paths := h.paths
  summaries := h.summaries
  callees := h.callees
  typed := h.typed
  entryReads := h.entryReads
  writes := h.writes
  tableOperands := h.tableOperands
  tablePaths := h.tablePaths
  callWrites := h.callWrites
  regions := h.regions
  ends := h.ends
  parts := h.parts
  entries := h.entries
  runs := h.runs
  declarations := h.declarations

/-! ## Machines on a way -/

section Ways

variable {C P : Type} [Code C P] {c : C} {env : Env} {m u x : Machine P}

theorem upTo_earlier (path : Reaches c env u m) (h : UpTo c env u x)
    (reach : Reaches c env (Machine.start c) u) : UpTo c env m x := by
  rcases h with ⟨start, v, src, step, rest⟩ | ⟨_, rfl⟩
  · exact .inl ⟨start, v, src, step, rest.trans path⟩
  · exact .of_path reach path

/-- A way ends with a step to its last machine, or has none. -/
theorem reaches_last (h : Reaches c env u m) :
    u = m ∨ ∃ v src, Reaches c env u v ∧ stepAt c env v src = some m := by
  induction h with
  | refl => exact .inl rfl
  | step a b d src step rest ih =>
    rcases ih with rfl | ⟨v, src', path, last⟩
    · exact .inr ⟨a, src, .refl _, step⟩
    · exact .inr ⟨v, src', .step _ _ _ src step path, last⟩

/-- An execution goes on from each of its machines to its newest. -/
theorem reaches_newest : ∀ {prior : List (Machine P)} {m n : Machine P} {later : List (Machine P)},
    Execution c env (m :: prior) → (n :: later) <:+ (m :: prior) → Reaches c env n m
  | [], m, n, later, _, sub => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · cases eq
      exact .refl _
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | m0 :: prior, m, n, later, ex, sub => by
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · cases eq
      exact .refl _
    · obtain ⟨⟨src, step⟩, earlier⟩ := execution_tail ex
      exact (reaches_newest earlier shorter).tail step

end Ways

/-! ## The machines before one that lands -/

namespace Realized

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- What the steps to `m` give at `m`: each row stepped from on a way there realizes
its node and has the facts and answers of a source, both invariants hold
throughout, and the bodies entered at `m` have a first node. Nothing is said of the
row of `m`. Chapter 7's facts are those of the machine's own run (`run`). -/
structure Landed (R : Realized C P Ty) (m : Machine P) : Prop where
  arrived : R.run.Arrived m
  past : R.run.Before R.run.SourceFacts m
  runs : ∀ u, UpTo R.code R.env m u → R.run.AgreedRun u
  nodes : R.run.EntryNodes m
  live : m.statementsLive

namespace Landed

variable {R : Realized C P Ty} {m m' u : Machine P} {src : StepSource}

theorem reaches (h : R.Landed m) : Reaches R.code R.env (Machine.start R.code) m := run_at.mp h.arrived.2.2.1

theorem run (h : R.Landed m) : R.run.AgreedRun m := h.runs m (.inr ⟨trivial, rfl⟩)

/-- A machine stepped from is a source of chapter 7's. -/
theorem source (h : R.Landed m) (before : StrictlyBefore R.code R.env m u) : R.run.Reached u := by
  obtain ⟨start, v, src, step, rest⟩ := before
  have here : R.run.At u := run_at.mpr start
  have goes : R.run.Goes u src v := step
  have path : R.run.Passes v m := run_passes.mpr rest
  have bare := SeqRun.ReachedOver.passed h.arrived here goes path
  exact ⟨bare.1, h.past u v src here goes path, bare.2.2.1, bare.2.2.2.1,
    fun x y src' reach step' later => h.past x y src' reach step' (SeqRun.Passes.trans later (.step _ _ _ src goes path)),
    bare.2.2.2.2.2⟩

/-- A source at which the invariants hold throughout lands. -/
theorem of_reached (reached : R.run.Reached m) (runs : ∀ u, UpTo R.code R.env m u → R.run.AgreedRun u) : R.Landed m :=
  ⟨SeqRun.ReachedOver.arrived reached, reached.2.2.2.2.1, runs, SeqRun.ReachedWith.entryNodes reached,
    SeqRun.ReachedWith.statementsLive reached⟩

/-- A machine stepped from landed before. -/
theorem before (h : R.Landed m) (before : StrictlyBefore R.code R.env m u) : R.Landed u :=
  of_reached (h.source before) fun x at_ => h.runs x (by
    obtain ⟨start, v, src, step, rest⟩ := before
    exact upTo_earlier (.step _ _ _ src step rest) at_ start)

theorem upTo (h : R.Landed m) (at_ : UpTo R.code R.env m u) : R.Landed u := by
  rcases at_ with before | ⟨_, rfl⟩
  · exact h.before before
  · exact h

/-- The step to the machine, from a source on a way there. -/
theorem edge (h : R.Landed m) (reach : Reaches R.code R.env (Machine.start R.code) u)
    (step : stepAt R.code R.env u src = some m) : R.run.Edge u src m :=
  ⟨Kernel.capturesKept_of_realizes h.arrived.1 ⟨run_at.mpr reach, step, .refl _⟩, h.arrived, h.nodes, h.live⟩

/-- What a step of an execution to a landed machine gives of its source. -/
theorem back (h : R.Landed m) (reach : Reaches R.code R.env (Machine.start R.code) u)
    (step : stepAt R.code R.env u src = some m) :
    R.Landed u ∧ R.run.Reached u ∧ R.run.AgreedRun u ∧ R.run.Edge u src m :=
  ⟨h.before ⟨reach, m, src, step, .refl _⟩, h.source ⟨reach, m, src, step, .refl _⟩, h.runs u (.inl ⟨reach, m, src, step, .refl _⟩),
    h.edge reach step⟩

/-- One step more: the machine `m` is a source, as its row was executed, and each
other source of a step to `n` is one too. The invariants hold at `n` by the step's
edge, whose entry nodes are asked of the bodies entered and not of the row of
`n`. -/
theorem step {n : Machine P} (reached : R.run.Reached m) (runs : ∀ u, UpTo R.code R.env m u → R.run.AgreedRun u)
    (edge : R.run.Edge m src n) (step : stepAt R.code R.env m src = some n)
    (others : ∀ u src', Reaches R.code R.env (Machine.start R.code) u → stepAt R.code R.env u src' = some n →
      R.Landed u ∧ R.run.Reached u) : R.Landed n := by
  have run : R.run.AgreedRun n := agreedRun_step returnAgrees R.run m n src reached edge (runs m (.inr ⟨trivial, rfl⟩)) step
  have split : ∀ u, StrictlyBefore R.code R.env n u → ∃ v src', Reaches R.code R.env (Machine.start R.code) v ∧
      stepAt R.code R.env v src' = some n ∧ Reaches R.code R.env u v := by
    rintro u ⟨start, v, src', first, rest⟩
    rcases reaches_last rest with rfl | ⟨x, y, path, last⟩
    · exact ⟨u, src', start, first, .refl _⟩
    · have whole : Reaches R.code R.env u x := .step _ _ _ src' first path
      exact ⟨x, y, start.trans whole, last, whole⟩
  refine ⟨edge.arrived, fun u v src' start first rest => ?_, fun u at_ => ?_, edge.entries, edge.live⟩
  · obtain ⟨x, y, reach, last, path⟩ := split u ⟨run_at.mp start, v, src', first, run_passes.mp rest⟩
    exact (SeqRun.ReachedWith.earlier (others x y reach last).2 start (run_passes.mpr path)).2.1
  · rcases at_ with before | ⟨_, rfl⟩
    · obtain ⟨x, y, reach, last, path⟩ := split u before
      exact (others x y reach last).1.runs u (.of_path before.1 path)
    · exact run

end Landed

end Realized

/-- A machine whose rows realize their nodes over its own run begins no site. -/
theorem launchFreeAt_of_rows {Ty : Type} [DecidableEq Ty] {Q : Realized (Started SiteCode) SourcePt Ty}
    {m : Machine SourcePt} (rows : Q.run.rowsRealizeAt m) : PlainPoints.LaunchFreeAt Q.code Q.env m := by
  intro s st f store events members cells next run row
  obtain ⟨fn, j, _, step, _⟩ := rows s st f (run_running.mpr run)
  have step : stepRealizes Q.tc (Q.val m f) Q.prog Q.nodeOf Q.pr fn j m.store f.act (rowStoreBefore Q.code m st f)
      st.frames (execRow st.reach (Code.rowAt Q.code f.point f.act) m.store []) = true := step
  rw [row] at step
  exact PlainPoints.overlap_unrealized step

/-- An arrival is before every launch: no executed row on a way there began an
overlap site. -/
theorem launchFree_of_arrived {Ty : Type} [DecidableEq Ty] {Q : Realized (Started SiteCode) SourcePt Ty}
    {m : Machine SourcePt} (h : Q.run.Arrived m) : PlainPoints.LaunchFree Q.code Q.env m := by
  intro u before
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := h.1
  exact launchFreeAt_of_rows (steps u (.inl (run_strictlyBefore.mpr before)))

/-- So no arrival holds after a machine where a launch stood ready. -/
theorem arrived_no_launch {Ty : Type} [DecidableEq Ty] {Q : Realized (Started SiteCode) SourcePt Ty}
    {m u : Machine SourcePt} (before : StrictlyBefore Q.code Q.env m u) (launch : ¬ PlainPoints.LaunchFreeAt Q.code Q.env u) :
    ¬ Q.run.Arrived m :=
  fun h => launch (launchFree_of_arrived h u before)

/-- What the code and its reader give of the accesses a row or a guard attempts,
whether or not it goes on (part L2, #1225). It is a premise beside the evidence of
a prefix, and only what a machine's own row does next asks it: no arrival does. -/
structure AttemptsMatch (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) : Prop where
  attempts : (w.realized src env start received).run.RowsAttemptTheirNode
  saves : ∀ (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn j : Nat)
    (c : Ctx R.BodyTy) (a : AState R.BodyTy) (node : Node R.BodyTy),
    (w.realized src env start received).run.Running m s st f →
    (w.realized src env start received).nodeOf f.point = some (fn, j) →
    nodeAt? (w.realized src env start received).tc (w.realized src env start received).prog
      (w.realized src env start received).pr fn j = some (c, a, node) →
    (Code.rowAt (w.realized src env start received).code f.point f.act).attemptsAll st.reach
      (fun row now _ => savesPrepared f.readAct node row now) m.store [] = true
  headers : (w.realized src env start received).run.HeadersMatchTheirStatements

/-! ## The premises at one machine -/

/-- What the steps that lead to `m` give, beside the static premises. -/
structure LandsAt (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) (m : Machine SourcePt) : Prop extends
    StaticPremises w permits src env start received where
  /-- #2279 removes this restriction on the execution when arrivals
  account for the frozen values that a strand can read. -/
  frozenUnread : FrozenUnread (P := SourcePt) (R.started src start received) env
  /-- No executed row began an overlap site. -/
  launchFree : PlainPoints.LaunchFree (R.started src start received) env m
  landed : (w.realized src env start received).Landed m
  /-- Each range the store held has a count that is a `u64`. -/
  counted : ∀ u, UpTo (R.started src start received) env m u → ∀ p h, u.store.get? p = some h → h.counted
  /-- The handles were counted where the execution went on. -/
  count : ∀ u, UpTo (R.started src start received) env m u → u.ended = none →
    StrandCount.Count (w.realized src env start received).run (fun _ => 0) u

/-- What holds at a machine whose row was executed as its node has it. -/
structure RunsAt (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed) (m : Machine SourcePt) : Prop extends
    LandsAt w permits src env start received m where
  source : (w.realized src env start received).run.Reached m

variable {m n u : Machine SourcePt} {prior later : List (Machine SourcePt)}

namespace LandsAt

theorem static (h : LandsAt w permits src env start received m) :
    StaticPremises w permits src env start received := h.toStaticPremises

theorem reaches (h : LandsAt w permits src env start received m) :
    Reaches (R.started src start received) env (Machine.start (R.started src start received)) m := h.landed.reaches

theorem run (h : LandsAt w permits src env start received m) : (w.realized src env start received).run.AgreedRun m :=
  h.landed.run

/-- The row of a machine stepped from before was executed. -/
theorem before (h : LandsAt w permits src env start received m)
    (before : StrictlyBefore (R.started src start received) env m u) : RunsAt w permits src env start received u := by
  have up : ∀ x, UpTo (R.started src start received) env u x → UpTo (R.started src start received) env m x := by
    obtain ⟨start', v, from_, step, rest⟩ := before
    exact fun x at_ => upTo_earlier
      (.step _ _ _ from_ step rest) at_ start'
  exact ⟨⟨h.toStaticPremises, h.frozenUnread, launchFree_of_arrived (h.landed.before before).arrived, h.landed.before before,
    fun x at_ => h.counted x (up x at_), fun x at_ => h.count x (up x at_)⟩, h.landed.source before⟩

theorem from_ (h : LandsAt w permits src env start received m) {by_ : StepSource}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) u)
    (step : stepAt (R.started src start received) env u by_ = some m) : RunsAt w permits src env start received u :=
  h.before ⟨reach, m, by_, step, .refl _⟩

/-- The row of each earlier machine of an execution was executed. -/
theorem earlier (h : LandsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior)) (sub : (n :: later) <:+ prior) :
    RunsAt w permits src env start received n := by
  have longer : later.length + 1 < (m :: prior).length := by
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega
  obtain ⟨n1, sub1, from_, step⟩ := next_machine (m :: prior) n later ex (sub.trans (List.suffix_cons _ _)) longer
  have reach := newest_reached (execution_suffix _ n later ex (sub.trans (List.suffix_cons _ _)))
  exact h.before ⟨reach, n1, from_, step, reaches_newest ex sub1⟩

/-- Each machine of an execution to `m` landed. -/
theorem suffix (h : LandsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior)) (sub : (n :: later) <:+ (m :: prior)) :
    LandsAt w permits src env start received n := by
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · cases eq
    exact h
  · exact (h.earlier ex shorter).toLandsAt

theorem edge (h : LandsAt w permits src env start received m) {by_ : StepSource}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) u)
    (step : stepAt (R.started src start received) env u by_ = some m) :
    (w.realized src env start received).run.Edge u by_ m := h.landed.edge reach step

theorem countedAt (h : LandsAt w permits src env start received m) : ∀ p v, m.store.get? p = some v → v.counted :=
  h.counted m (.inr ⟨trivial, rfl⟩)

end LandsAt

namespace RunsAt

theorem owned (h : RunsAt w permits src env start received m) :
    (w.realized src env start received).run.Reached m ∧ (w.realized src env start received).run.AgreedRun m :=
  ⟨h.source, h.landed.run⟩

theorem suffix (h : RunsAt w permits src env start received m)
    (ex : Execution (R.started src start received) env (m :: prior)) (sub : (n :: later) <:+ (m :: prior)) :
    RunsAt w permits src env start received n := by
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · cases eq
    exact h
  · exact h.toLandsAt.earlier ex shorter

/-- The row itself begins no overlap site. -/
theorem noLaunch (h : RunsAt w permits src env start received m) :
    PlainPoints.LaunchFreeAt (R.started src start received) env m := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, steps, _⟩ := h.source.1
  exact launchFreeAt_of_rows (steps m (.inr ⟨trivial, rfl⟩))

end RunsAt

/-- Without a launch no member runs, independently of what the rows read. -/
theorem SitePremises.memberFree (h : SitePremises w permits src env start received)
    (quiet : LaunchesNone (R.started src start received) env) :
    (w.realized src env start received).MemberFree :=
  Kernel.memberFree h.accepts h.contexts.sites h.rows.texts h.rows.once quiet

/-- The ownership facts used to reconstruct the creation history at a call.
They apply also when an argument selects inside a frozen object. -/
theorem SitePremises.reachedAt (h : SitePremises w permits src env start received)
    (quiet : LaunchesNone (R.started src start received) env)
    (free : RaceFreeRuns (R.started src start received) env)
    (m : Machine SourcePt)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) :
    let run := (w.realized src env start received).run
    run.Reached m ∧ BeginsUnheld run m ∧ run.AgreedRun m ∧ HandlesCountedIn m := by
  have real := codeRealizes h.accepts h.ownership free quiet
  exact reached_of_realizes (R := w.realized src env start received) (h.memberFree quiet) real
    (h.ownership.holds free quiet) h.ownership.constants (h.ownership.handles free) (h.ownership.quiet free)
    (h.ownership.walks free) (h.ownership.starts free) h.ownership.waits (h.ownership.contents h.accepts free quiet)
    (h.ownership.frozen free quiet) (h.ownership.types free) h.ownership.literals m reach

/-- Use one history for every argument evaluated by the current row.
The registry and the typing of the handles come from its predecessors,
including when an earlier argument has since moved its handle. -/
theorem SitePremises.creationCount (h : SitePremises w permits src env start received)
    (quiet : LaunchesNone (R.started src start received) env)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    (live : m.ended = none) :
    ∃ H, HandleTypes.Trail (w.realized src env start received).run m H ∧
      StrandCount.Count (w.realized src env start received).run (fun _ => 0) m (some H) := by
  have plain := h.memberFree quiet
  have reached := (h.reachedAt quiet free m reach).1
  obtain ⟨H, trail⟩ := HandleTypes.Trail.of_reaches reached.2.2.1
  have past : CountSteps.EvidenceBefore (w.realized src env start received).run m := by
    intro u _ _ start' _ _
    have here := h.reachedAt quiet free u (Realized.run_at.mp start')
    exact ⟨here.1, here.2.2.1, run_rowsKeepHandles plain (h.ownership.handles free) u,
      run_exits plain (h.ownership.walks free) u, run_hostValues plain (h.ownership.quiet free) u,
      run_starts plain (h.ownership.starts free) u⟩
  exact ⟨H, trail, CountSteps.trailed h.ownership.literals trail (SeqRun.ReachedOver.arrived reached)
    past (fun u _ _ _ _ _ => run_rowsKeepHandleTypes plain (h.ownership.types free) u) live⟩

/-- An execution of a described program runs no member. -/
theorem DescribePremises.memberFree (h : DescribePremises w permits src env start received) :
    (w.realized src env start received).MemberFree :=
  h.toSitePremises.memberFree h.unlaunched

/-- The old premises: every reachable machine executes its next row as its node
has it. -/
theorem DescribePremises.runsAt (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m) :
    RunsAt w permits src env start received m := by
  have plain := h.memberFree
  have all := h.toSitePremises.reachedAt h.unlaunched free
  have reached : ∀ u, UpTo (R.started src start received) env m u →
      Reaches (R.started src start received) env (Machine.start (R.started src start received)) u :=
    fun u at_ => at_.elim (fun before => before.1) fun now => now.2 ▸ reach
  have landed : (w.realized src env start received).Landed m :=
    Realized.Landed.of_reached (all m reach).1 fun u at_ => (all u (reached u at_)).2.2.1
  refine ⟨⟨h.static, h.frozenUnread free, launchFree_of_arrived landed.arrived, landed,
    fun u at_ => h.ownership.counted free u (reached u at_), fun u at_ live => ?_⟩, (all m reach).1⟩
  refine (CountSteps.counted (run_rowsKeepHandles plain (h.ownership.handles free))
    (run_hostValues plain (h.ownership.quiet free)) (run_exits plain (h.ownership.walks free))
    (run_starts plain (h.ownership.starts free)) (all u (reached u at_)).1 (all u (reached u at_)).2.2.1).resolve_right fun ended => ?_
  have ended := ended.1
  rw [live] at ended
  cases ended

theorem DescribePremises.tries (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) : AttemptsMatch w src env start received :=
  ⟨run_attempts h.memberFree (h.ownership.attempts free), fun m s st f fn j c a node run point found =>
    (h.ownership.attempts free m s st f fn j c a node (h.memberFree.ordered run) point found).2, run_headers h.memberFree (h.ownership.headers free)⟩

theorem DescribePremises.lands (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior)) : LandsAt w permits src env start received m :=
  (h.runsAt free (newest_reached ex)).toLandsAt

end Kernel
