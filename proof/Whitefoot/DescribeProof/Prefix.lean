module

public import Whitefoot.DescribeProof.EdgeArrivals
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.HeaderParts
public import Whitefoot.DescribeProof.Headers.Whole
public import Whitefoot.DescribeProof.ObjectPrefix
public import Whitefoot.DescribeProof.ObjectStates
public import Whitefoot.DescribeProof.Others.Proved
public import Whitefoot.DescribeProof.Rows
public import Whitefoot.DescribeProof.SitePrepares
public import Whitefoot.DescribeProof.SiteReturns

/-! # Description at one execution prefix

Histories are newest first. Keep the actual tail when consulting an earlier
call, even when several executions reach the same machine.

`ProgramFacts` holds what the source and its acceptance give. `LocalAt` holds
what the execution to one machine gives, each at the strand, frame, row or step
that uses it; none of it speaks of another execution, of a row the machine would
execute next, or of the description it leads to. From both and the descriptions
of the strict predecessors come the eight fields of `PiecesAt` (`others_field`
to `sites_field`), the description of the machine (`prefix_description`) and,
along one history, of every machine of it (`prefixes_described`). What an
outgoing row does is asked separately, once its machine is described
(`prefix_pieces`).

`local_of_prefix` proves the ownership part of `LocalAt` from what the executed
rows give (`LandsAt`), where no row launched a site: up to and including the
machine at which a strand first stands before a launch. Past a launch those
fields are inputs, which chapter 7 describes and this chapter does not yet (#2253). -/

@[expose] public section


namespace Kernel.DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- Restrict the strict predecessor hypothesis to actual, nonempty tails. -/
theorem earlier_history {C : Type} [Code C SourcePt] {c : C}
    {X : Machine SourcePt → List (Machine SourcePt) → Prop}
    (ex : Execution c env (m :: prior))
    (past : ∀ u v from_, Reaches c env (Machine.start c) u →
      stepAt c env u from_ = some v → Reaches c env v m → ∀ ys, Execution c env (u :: ys) → X u ys) :
    ∀ u ys, (u :: ys) <:+ prior → X u ys := by
  induction prior generalizing m with
  | nil =>
    intro u ys sub
    cases List.suffix_nil.mp sub
  | cons n rest ih =>
    obtain ⟨⟨from_, step⟩, tail⟩ : (∃ from_, stepAt c env n from_ = some m) ∧
        Execution c env (n :: rest) := ex
    intro u ys sub
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact past _ _ _ (newest_reached tail) step (.refl _) _ tail
    · exact ih tail (fun a b fromA reach first path =>
        past a b fromA reach first (path.tail step)) u ys shorter

/-- Earlier descriptions and argument transfers are used at the exact same suffix. -/
theorem prefix_inputs (ex : Execution (R.started src start received) env (m :: prior)) (order : NoneTaken m)
    (members : ∀ n ∈ m :: prior, n.CallsOrLaunch (R.code src))
    (past : ∀ u v from_, Reaches (R.started src start received) env (Machine.start (R.started src start received)) u →
      stepAt (R.started src start received) env u from_ = some v →
      Reaches (R.started src start received) env v m → ∀ ys, Execution (R.started src start received) env (u :: ys) →
        R.Described src env start (u :: ys) ∧ CallsTake R src env start u ys) :
    DescribedSoFar (R := R) src env start received m prior ∧
      ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later := by
  have earlier := earlier_history (X := fun u ys =>
    R.Described src env start (u :: ys) ∧ CallsTake R src env start u ys) ex past
  refine ⟨⟨ex, order, members, ?_⟩, fun n later sub => (earlier n later sub).2⟩
  intro ms sub
  cases ms with
  | nil => exact True.intro
  | cons n later => exact (earlier n later sub).1

/-- What the source, its acceptance and the settings give, of no execution. -/
structure ProgramFacts (R : Reader) (src : SourceProgram) : Prop where
  known : CodeKnown R src
  accepts : R.Accepts src
  reads : R.Reads src
  validity : ReadsTrace (R.setting src) (R.history src)
  types : TypesMatch (R.stateParams src) (R.cells src) (R.ownType src)
  sites : SitesFormed (R.code src)

/-- What a loop's header keeps of a referent follows the store over each back
edge (#2128). -/
theorem ProgramFacts.parts (facts : ProgramFacts R src) :
    ∀ p q, FormsProof.PartsFollow (R.symbolic src) (R.derives src) p q :=
  FormsProof.parts_follow facts.known.laws facts.known.formed facts.known.states

/-- What the execution to `m` gives at the places its arrivals read.

- `source`, `counted`: the points and the held values of the calls and stores
  already passed;
- `localReturns` to `invariants`: that what a passed return's or invariant's
  clauses read is there;
- `entries` to `host`: what an entry or a return that has happened left;
- `entry`, `further`: the join or header the arrival passed;
- `seen`: that the state at each arrival an edge of its step reaches covers it;
- `back`: that a binding valid now was valid at the arrival's moment;
- `others`: what the last step left of a strand it did not move;
- `incoming`: the edge of the row that led to the arrival;
- `prepares`: that the step which read what a site's members are given left its
  activation's arrival as it was;
- `objects`: what the last step did to the shared objects;
- `rows`, `local_`: the rows whose steps were taken, and their places. -/
structure LocalAt (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  source : ∀ s act made earlier g strand store events c,
    CallRow R src prior s act made earlier g strand store events c → R.InSource src g.point
  counted : ∀ n ∈ m :: prior, ∀ p h, n.store.get? p = some h → h.counted
  localReturns : ReturnReadsOf R src (fun callee => R.declaration src callee = none) m prior
  externalReturns : ReturnReadsOf R src (fun callee => (R.declaration src callee).isSome = true) m prior
  invariants : InvariantReads R src m prior
  entries : EntryDescribed R src env start m prior
  store : ReturnKeepsStore R src env start m prior
  guarantees : ReturnGivesGuarantees R src env start m prior
  inPlace : InPlaceCallDescribed R src env start m prior
  host : HostCallDescribed R src env start m prior
  entry : JoinsEnter R src m prior
  further : IterationKeeps R src m prior
  seen : EdgesSeen R src m prior
  back : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ t ends, R.Moment src m prior s f t ends →
    ∀ state : State (R.setting src), ∀ x, BindingBack m f t ends state x
  others : Others.OthersLocal R src m prior
  incoming : ArrivalsReached R src env start m prior
  prepares : ∀ s f, Ready m s f → Reader.Prepares (m :: prior) s f → StepKeepsArrival R src m prior s f
  objects : ∀ n rest, prior = n :: rest → ObjectPrefix.ObjectStep R src env m n rest
  rows : MemberStacks.SourceRowsTo (R.started src start received) env m
  local_ : ∀ n ∈ m :: prior, RowsStayLocalIn (R.started src start received) env n

section Fields

variable (facts : ProgramFacts R src) (so : DescribedSoFar (R := R) src env start received m prior)
  (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later)
  (here : LocalAt R src env start received m prior)

include facts so here

theorem others_field : OthersKeep R src env m prior :=
  Others.others_at facts.known.states facts.validity so.execution here.others

theorem objects_field : R.ObjectStatesHold src env start (m :: prior) :=
  ObjectPrefix.objects_prefix facts.types so.execution
    (fun n rest eq => (so.before (n :: rest) (by rw [eq]; exact List.suffix_refl _)).2) here.objects

theorem reads_field : ReadsThere R src m prior :=
  readsAtPrefix facts.reads facts.known.laws so.execution here.counted here.localReturns here.externalReturns here.invariants

omit facts so in
theorem joins_field : JoinsTake R src m prior := joinsTake_of here.entry here.further

omit so in
theorem since_field : ∀ s f, Ready m s f → Reader.Arrives (m :: prior) s f → ∀ t ends, R.Moment src m prior s f t ends →
    ∀ a, R.ValidIn src f.readAct t ends (SPt.of f.point) a →
      R.ValidFrom src f.readAct (SPt.of f.point) a (R.reading src m prior s f) :=
  fun s f ready arrives t ends moment _ valid =>
    moment_from_at facts.validity (here.back s f ready arrives t ends moment) valid

theorem sites_field : SiteStepsTake R src env start m prior :=
  SiteSteps.site_steps facts.accepts facts.reads facts.known.laws facts.validity facts.sites facts.known.formed facts.parts
    here.rows here.local_ here.prepares so

include calls

theorem enters_field : EntersAndReturns R src env start m prior :=
  entersAndReturns here.source facts.known so (reads_field facts so here) (fun p a inputs run => by
    obtain ⟨st, _, state, _⟩ := facts.known.covered p a inputs run
    exact ⟨st, state⟩) calls here.entries here.store here.guarantees here.inPlace here.host

/-- No outgoing row of the newest machine is needed to establish its input. -/
theorem prefix_description : R.DescribedBefore src env start (m :: prior) := by
  intro ms sub
  rcases List.suffix_cons_iff.mp sub with rfl | shorter
  · exact describe_incoming facts.known so (others_field facts so here) here.incoming (objects_field facts so here)
      (reads_field facts so here) (enters_field facts so calls here) (joins_field here) here.seen (since_field facts here)
      (sites_field facts so here)
  · exact so.before ms shorter

/-- `rows`, the eighth field, joins the incoming edge with what the machine's
own rows do, which may take the description above. -/
theorem prefix_pieces
    (outgoing : R.Described src env start (m :: prior) → ArrivalsReached R src env start m prior →
      RowsTake R src env start m prior) : PiecesAt R src env start m prior where
  others := others_field facts so here
  rows := outgoing (prefix_description facts so calls here _ (List.suffix_refl _)) here.incoming
  objects := objects_field facts so here
  reads := reads_field facts so here
  enters := enters_field facts so calls here
  joins := joins_field here
  seen := here.seen
  since := since_field facts here
  sites := sites_field facts so here

/-- Every ready strand of the history is described, and a strand stuck for a
reason of an operation's reached a site that is undefined. -/
theorem prefix_conclusions
    (outgoing : R.Described src env start (m :: prior) → ArrivalsReached R src env start m prior →
      RowsTake R src env start m prior) :
    ArrivalsDescribedIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      (m :: prior) ∧
    ∀ s why, RunsSource (R := R) src m s → stepStrand (R.code src) env m s = .stop (.stuck why) →
      stuckOwner why = some .operations → R.SiteReached src := by
  have all := prefix_description facts so calls here
  refine ⟨?_, (prefix_pieces facts so calls here outgoing).rows.stops (all _ (List.suffix_refl _))⟩
  have arrivals := arrivals_in_view (R := R) (src := src) (start := start) (received := received)
    so.execution id (fun _ => rfl) (by
    intro n earlier sub
    rw [List.map_id]
    exact (all (n :: earlier) sub).1)
  rw [List.map_id] at arrivals
  exact arrivals

end Fields

/-- The description at a machine from its strict predecessors, in the shape a
common induction over executions supplies them. -/
theorem description_step (facts : ProgramFacts R src)
    (ex : Execution (R.started src start received) env (m :: prior)) (order : NoneTaken m)
    (members : ∀ n ∈ m :: prior, n.CallsOrLaunch (R.code src))
    (past : ∀ u v from_, Reaches (R.started src start received) env (Machine.start (R.started src start received)) u →
      stepAt (R.started src start received) env u from_ = some v →
      Reaches (R.started src start received) env v m → ∀ ys, Execution (R.started src start received) env (u :: ys) →
        R.Described src env start (u :: ys) ∧ CallsTake R src env start u ys)
    (here : DescribedSoFar (R := R) src env start received m prior → LocalAt R src env start received m prior) :
    R.DescribedBefore src env start (m :: prior) := by
  obtain ⟨so, calls⟩ := prefix_inputs ex order members past
  exact prefix_description facts so calls (here so)

/-- Along one history, each machine is described before its outgoing calls are
used, and those before the next machine. -/
theorem prefixes_described (facts : ProgramFacts R src) : ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt),
    Execution (R.started src start received) env (m :: prior) → NoneTaken m →
    (∀ n ∈ m :: prior, n.CallsOrLaunch (R.code src)) →
    (∀ n later, (n :: later) <:+ (m :: prior) → DescribedSoFar (R := R) src env start received n later →
      LocalAt R src env start received n later) →
    (∀ n later, (n :: later) <:+ (m :: prior) → DescribedSoFar (R := R) src env start received n later →
      CallsTake R src env start n later) →
    R.DescribedBefore src env start (m :: prior) ∧
      ∀ n later, (n :: later) <:+ (m :: prior) → CallsTake R src env start n later := by
  intro prior
  induction prior with
  | nil =>
    intro m ex order members inputs outgoing
    have so : DescribedSoFar (R := R) src env start received m [] := ⟨ex, order, members, fun ms sub => by
      rw [List.suffix_nil.mp sub]
      exact True.intro⟩
    have none_ : ∀ n later, (n :: later) <:+ ([] : List (Machine SourcePt)) → CallsTake R src env start n later :=
      fun _ _ sub => absurd (List.suffix_nil.mp sub) (List.cons_ne_nil _ _)
    refine ⟨prefix_description facts so none_ (inputs m [] (List.suffix_refl _) so), fun n later sub => ?_⟩
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact outgoing _ _ (List.suffix_refl _) so
    · exact none_ n later shorter
  | cons m0 rest ih =>
    intro m ex order members inputs outgoing
    have onto : ∀ {ms}, ms <:+ (m0 :: rest) → ms <:+ (m :: m0 :: rest) := fun sub => sub.trans (List.suffix_cons _ _)
    obtain ⟨before, calls⟩ := ih m0 (execution_tail ex).2 (noneTaken_before ex order)
      (fun n hn => members n (List.mem_cons_of_mem _ hn))
      (fun n later sub => inputs n later (onto sub)) (fun n later sub => outgoing n later (onto sub))
    have so : DescribedSoFar (R := R) src env start received m (m0 :: rest) := ⟨ex, order, members, before⟩
    refine ⟨prefix_description facts so calls (inputs m _ (List.suffix_refl _) so), fun n later sub => ?_⟩
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact outgoing _ _ (List.suffix_refl _) so
    · exact calls n later shorter

/-! ## The ownership part of the local facts, where no row launched a site -/

/-- The fields of `LocalAt` that other parts' proofs give, and what
`local_of_prefix` takes of earlier rows.

- `launch`: of a strand that stands where a site is launched from values already
  read, that the site is a run whose first statement does not wait (`RunLaunch`).
  It is false of a counted loop, whose launch point nothing here describes (#2142).
  It is asked of that strand's frame alone, and of no other strand;
- `steps`: the edges the rows already executed took;
- `expressions`: what the last row evaluated. -/
structure PartsAt (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  launch : ∀ s f, Ready m s f → Reader.AtLaunch f → SiteSteps.RunLaunch R src f
  steps : ∀ n later, (n :: later) <:+ prior → StepsTakeEdges R src env start n later
  expressions : ∀ n later, prior = n :: later → ExpressionsTake R src env start n later
  library : ∀ n later, prior = n :: later → LibraryEntered R src env start n later
  localReturns : ReturnReadsOf R src (fun callee => R.declaration src callee = none) m prior
  externalReturns : ReturnReadsOf R src (fun callee => (R.declaration src callee).isSome = true) m prior
  invariants : InvariantReads R src m prior
  entries : EntryDescribed R src env start m prior
  store : ReturnKeepsStore R src env start m prior
  guarantees : ReturnGivesGuarantees R src env start m prior
  inPlace : InPlaceCallDescribed R src env start m prior
  host : HostCallDescribed R src env start m prior
  entry : JoinsEnter R src m prior
  further : IterationKeeps R src m prior
  seen : EdgesSeen R src m prior
  local_ : ∀ n ∈ m :: prior, RowsStayLocalIn (R.started src start received) env n

/-- **What the executed rows give of a machine's local facts.** The kept roots,
the bindings valid at an arrival's moment, the arrivals of the last row and what
the last step did to the shared objects are proved, for every strand, also for one
that has just read what a run's members are given; `parts` has the rest. -/
theorem local_of_prefix {w : Witness R} {permits : HostPermits} (facts : ProgramFacts R src) (covered : StepStaysCovered)
    (h : LandsAt w permits src env start received m)
    (so : DescribedSoFar (R := R) src env start received m prior) (parts : PartsAt R src env start received m prior) :
    LocalAt R src env start received m prior where
  source := fun _ _ _ _ _ _ _ _ _ row => SiteCode.has_of_ran h.contexts.sites
    (Others.ready_plain (h.earlier so.execution row.before) row.ready) row.row
  counted := fun _ mem => by
    obtain ⟨_, _, eq⟩ := List.append_of_mem mem
    exact (h.suffix so.execution ⟨_, eq.symm⟩).countedAt
  localReturns := parts.localReturns
  externalReturns := parts.externalReturns
  invariants := parts.invariants
  entries := parts.entries
  store := parts.store
  guarantees := parts.guarantees
  inPlace := parts.inPlace
  host := parts.host
  entry := parts.entry
  further := parts.further
  seen := parts.seen
  back := fun _ _ ready arrives _ _ moment state x => moment_back h so.execution ready arrives moment state x
  others := Others.others_local h covered so
  incoming := Arrivals.arrivals_reached covered facts.known facts.parts h so
    (Others.keeps_arrivals h covered so) parts.steps
  prepares := fun s f ready comes => SiteSteps.prepares h covered so ready comes (parts.launch s f ready comes.2)
  objects := by
    rintro n rest rfl
    exact ObjectStates.objectStep h covered (parts.library n rest rfl) (parts.expressions n rest rfl) so
  rows := .of_launchFree (b := R.started src start received) (sourceJudged h.accepts) h.contexts.sites h.rows.texts h.rows.once h.launchFree
  local_ := parts.local_

/-- The description of a machine from its executed prefix, up to and including
one at which a site is about to be launched. -/
theorem landed_description {w : Witness R} {permits : HostPermits} (facts : ProgramFacts R src) (covered : StepStaysCovered)
    (h : LandsAt w permits src env start received m)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later)
    (parts : PartsAt R src env start received m prior) : R.DescribedBefore src env start (m :: prior) :=
  prefix_description facts so calls (local_of_prefix facts covered h so parts)

/-- The eight fields there, with the outgoing rows apart. -/
theorem landed_pieces {w : Witness R} {permits : HostPermits} (facts : ProgramFacts R src) (covered : StepStaysCovered)
    (h : LandsAt w permits src env start received m)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (calls : ∀ n later, (n :: later) <:+ prior → CallsTake R src env start n later)
    (parts : PartsAt R src env start received m prior)
    (outgoing : R.Described src env start (m :: prior) → ArrivalsReached R src env start m prior →
      RowsTake R src env start m prior) : PiecesAt R src env start m prior :=
  prefix_pieces facts so calls (local_of_prefix facts covered h so parts) outgoing

/-- The reads of the guards at such a machine, whose object states come first. -/
theorem landed_guards {w : Witness R} {permits : HostPermits} (facts : ProgramFacts R src) (covered : StepStaysCovered)
    (h : LandsAt w permits src env start received m)
    (so : DescribedSoFar (R := R) src env start received m prior) (parts : PartsAt R src env start received m prior)
    (kinds : GuardedStates.BeginsShared (R := R) src start received prior) : GuardedStates R src m :=
  GuardedStates.guarded_landed h covered so (objects_field facts so (local_of_prefix facts covered h so parts)) kinds

end Kernel.DescribeProof
