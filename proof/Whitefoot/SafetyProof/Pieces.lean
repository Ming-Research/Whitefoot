module

public import Whitefoot.DescribeProof.Headers.Entries
public import Whitefoot.DescribeProof.Headers.Iterations
public import Whitefoot.DescribeProof.ReferentVersions.Remaining
public import Whitefoot.SafetyProof.ArrivalPaths
public import Whitefoot.SafetyProof.EdgeFacts
public import Whitefoot.SafetyProof.RunCovered

/-!
# The pieces give the paths and the stops of an execution (part L8)

`piecesDescribe` proves `PiecesDescribe` from the pieces and from what the
single edges of an execution give. A walk to an arrival is a path of edges
(`EdgeFacts.pathOn`), and a run goes on over an edge because the path to where
it begins is measured (`EdgeFacts.seenOn`). Of the edges of an execution
satisfying `CallsOnly`, the reads, the joins and the iterations come from the
pieces, and `EdgesSupported` states the rest. `MemberEdgesGiven` states what
the edges give from the first machine that does not satisfy it.
-/

@[expose] public section


namespace Kernel

open DescribeProof StateProof

/-! ## The edges that lead to an execution's arrivals -/

/-- What the edges of an execution whose members are calls say of a parameter's
referent, at every machine of the execution with one choice of the activations'
effect rows: the writes of a row stay apart from the parameters and are listed in
its effects, a header's and a return's cuts hold of the versions they overlay,
each selection in a header's or an invariant's clauses is tracked or has its
type from the contents at entry, and a reference valid later was valid before
(`EdgeSupport`). It is asked at an edge once the walk to where the edge begins
is given, and speaks of no state at the edge's end. `edgesSupported`
(`SafetyProof/EdgesSupported.lean`) proves it. -/
def EdgesSupported : Prop :=
  RunsCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → ReferentVersions.LoopsPassTheirEntry → WrittenReferentsThere →
    EveryDescribed fun R src _ _ m prior => ∃ track : ActId → FormalTracking,
      ∀ u ys, (u :: ys) <:+ m :: prior → EdgeSupport R src track u ys

/-- What the edges of an execution with a machine outside `CallsOnly` give, each
machine as the source's statements have it, with one choice of the activations'
effect rows (`EdgeFacts`): beside what `EdgesSupported` asks, the reads of the
invariants' clauses, the joins' record, the entered headers and what a further
iteration keeps. `LoopStepsTaken`, `MemberInnerSteps` and `ArrivalPaths` rest on
it there (#2253). -/
def MemberEdgesGiven : Prop :=
  AcceptedCodeFormed → HeaderPartsFollow → EveryViewed fun R src _ _ m prior => ∃ track : ActId → FormalTracking,
    ∀ u ys, (u :: ys) <:+ m :: prior → ViewedEdges R src track (Machine.asStatements (R.code src)) u ys

/-! ## The composition -/

/-- The pieces give what part L8 owes of the executions in which no overlap
site's permission is taken: each arrival has the path of edges that led to it,
and no strand is stuck for a reason of an operation's. No premise says that a
state covers an arrival, or that a run goes on over an edge. -/
def PiecesDescribe : Prop :=
  EdgesSupported → MemberEdgesGiven → AcceptedCodeFormed → SourceRootsTyped → RowTakesActs →
    ObjectStatesKept → ClauseReadsAvailable → AcceptedOperationsDefined → EntriesAndReturns → WaysKept →
    ReferencesSelect → ReferentsTyped → ReferentVersions.LoopsPassTheirEntry → WrittenReferentsThere →
    HeadersLedAlike → SavedPlacesNamed → OthersAndAtomic → StartedCallsPrecede →
    HeaderPartsFollow → SiteStepsTaken → LaunchNamesKept → RunLaunchesTaken → LoopStepsTaken → MemberInnerSteps →
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received →
      OperationsInOrder (R := R) src env start received ∧ ArrivalPaths R src env start received

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- No strand of an execution that launches no site is about to launch one:
each runs at a point without a caller. -/
private theorem prepares_never {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (h : RunsAt w permits src env start received m) {s : StrandId} {f : Frame SourcePt} (ready : Ready m s f)
    (comes : Reader.Prepares (m :: prior) s f) : StepKeepsArrival R src m prior s f := by
  obtain ⟨_, _, _, _, launch⟩ := comes
  rw [Others.ready_plain h ready] at launch
  cases launch

/-- What a piece takes of an execution it takes of the execution each of its
machines ends. -/
theorem soFar_suffix {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior) {u : Machine SourcePt} {ys : List (Machine SourcePt)}
    (sub : (u :: ys) <:+ m :: prior) : DescribedSoFar (R := R) src env start received u ys := by
  rcases List.suffix_cons_iff.mp sub with eq | shorter
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact so
  · exact soFar_before so shorter

/-- The edges of an execution whose members are calls read it as it is. -/
theorem viewed_of_facts {track : ActId → FormalTracking} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (so : DescribedSoFar (R := R) src env start received m prior)
    (facts : ∀ u ys, (u :: ys) <:+ m :: prior → EdgeFacts R src track u ys) :
    ∀ u ys, (u :: ys) <:+ m :: prior → ViewedEdges R src track (Machine.asStatements (R.code src)) u ys := by
  intro u ys sub
  have calls := (soFar_suffix so sub).calls
  unfold ViewedEdges
  rw [Machine.asStatements_callsOrLaunch (calls u List.mem_cons_self),
    asStatements_callsOrLaunch (ms := ys) (fun n hn => calls n (List.mem_cons_of_mem _ hn))]
  exact facts u ys sub

theorem piecesDescribe : PiecesDescribe := by
  intro supported given formed typed rows objects reads defined enters ways references referents passes written led
    named others
    started parts sites kept launched looped inner R w permits src env start received h
  have covered := runsCovered
  have known := codeKnown covered formed started h.static
  have rules : MeasureRules R src := ⟨h.accepts, h.reads, h.laws⟩
  have joins := joinsAndEntries covered formed typed others rows (ways covered formed typed) references referents led named
    R w permits src env start received h
  have further := loopsGoOn covered formed typed others rows parts R w permits src env start received h
  have facts : RaceFreeRuns (R.started src start received) env → ∀ m prior,
      DescribedSoFar (R := R) src env start received m prior → ∃ track : ActId → FormalTracking,
        ∀ u ys, (u :: ys) <:+ m :: prior → EdgeFacts R src track u ys := fun free m prior so => by
    obtain ⟨track, support⟩ := supported covered formed typed (ways covered formed typed) references referents
      passes written R w permits src env start received h free m prior so
    refine ⟨track, fun u ys sub => ?_⟩
    have so' := soFar_suffix so sub
    exact { toEdgeSupport := support u ys sub
            reads := (reads covered formed R w permits src env start received h free u ys so').toInvariantReads
            joins := joins free u ys so'
            iterates := further free u ys so' }
  have pieces : RaceFreeRuns (R.started src start received) env → ∀ m prior, DescribedSoFar (R := R) src env start received m prior →
      PiecesAt R src env start m prior := fun free m prior so =>
    { others := others covered formed R w permits src env start received h free m prior so
      rows := rows covered formed typed others R w permits src env start received h free m prior so
      objects := objects covered formed typed others rows R w permits src env start received h free m prior so
      reads := reads covered formed R w permits src env start received h free m prior so
      enters := enters covered formed typed others rows reads parts R w permits src env start received h free m prior so
      joins := joinsTake_of (joins free m prior so) (further free m prior so)
      seen := by
        obtain ⟨track, each⟩ := facts free m prior so
        have seen := EdgeFacts.seenOn id rules h.sound so.execution so.inOrder (track := track) fun u ys sub => by
          simpa only [ViewedEdges, List.map_id, id_eq] using each u ys sub
        simpa only [List.map_id, id_eq] using seen
      since := fun _ _ ready arrives _ _ moment _ valid => moment_from (h.lands free so.execution) so.execution ready arrives moment valid
      sites := ⟨sites formed parts R w permits src env start received h.toSitePremises (.inr h.unlaunched) free m prior so,
        fun _ _ ready comes => prepares_never (h.runsAt free (newest_reached so.execution)) ready comes⟩ }
  have inner' : RaceFreeRuns (R.started src start received) env → ∀ m prior,
      ViewedSoFar (R := R) src env start received m prior →
        EdgesSeen R src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) ∧
          InnerSteps R src env start m prior := fun free m prior so => by
    obtain ⟨_, each⟩ := given formed parts R w permits src env start received h free m prior so
    have seen := EdgeFacts.seenOn (Machine.asStatements (R.code src)) rules h.sound so.execution so.inOrder each
    exact ⟨seen, inner formed parts R w permits src env start received h free m prior so seen⟩
  have viewed : RaceFreeRuns (R.started src start received) env →
      ∀ m prior, ViewedSoFar (R := R) src env start received m prior →
      (∀ s f, Ready (m.asStatements (R.code src)) s f → R.InSource src f.point →
        R.StrandDescribed src (m.asStatements (R.code src)) (prior.map (Machine.asStatements (R.code src))) s f) ∧
      R.ObjectStatesHold src env start (m :: prior) := fun free m prior so => by
    obtain ⟨seen, rest⟩ := inner' free m prior so
    refine ⟨fun s f ready source => ?_, rest.objects⟩
    by_cases launch : Reader.StepFrom m prior s (R.code src).launchesRun
    · exact launched kept formed R w permits src env start received h free m prior so s f ready launch
    · by_cases loop : Reader.StepFrom m prior s (R.code src).loopStep
      · exact looped formed parts R w permits src env start received h free m prior so seen s f ready source loop
      · exact rest.strands s f ready source launch loop
  refine ⟨⟨?_⟩, h.reads, ?_⟩
  · intro free m prior ex none_ _ s why source stuck owner
    by_cases calls : ∀ n ∈ m :: prior, n.CallsOnly (R.code src)
    · have all := all_described known (pieces free) prior m ex none_ calls
      have so : DescribedSoFar (R := R) src env start received m prior :=
        ⟨ex, none_, fun n hn => (calls n hn).orLaunch, fun ms suffix_ => all ms (suffix_.trans (List.suffix_cons m prior))⟩
      exact defined covered formed R src h.accepts h.reads h.laws h.sound
        ((pieces free m prior so).rows.stops (all _ (List.suffix_refl _)) s why source
          ((stepStrand_started (R.started src start received) env m s).symm.trans stuck) owner)
    · have members : ∃ n ∈ m :: prior, ¬ n.CallsOnly (R.code src) := by
        simpa only [Classical.not_forall, Classical.not_imp, exists_prop] using calls
      have all := all_viewed known (pieces free) (viewed free) prior m ex none_
      have so : ViewedSoFar (R := R) src env start received m prior :=
        ⟨ex, none_, members, fun ms suffix_ => all ms (suffix_.trans (List.suffix_cons m prior))⟩
      exact defined covered formed R src h.accepts h.reads h.laws h.sound
        ((inner' free m prior so).2.stops (all _ (List.suffix_refl _)) s why source
          ((stepStrand_started (R.started src start received) env m s).symm.trans stuck) owner)
  · intro free m prior ex none_ s f ready source
    have all := all_viewed known (pieces free) (viewed free) prior m ex none_
    obtain ⟨inputs, walk, _⟩ := (all _ (List.suffix_refl _)).1 s f ready source
    obtain ⟨track, each⟩ : ∃ track : ActId → FormalTracking,
        ∀ u ys, (u :: ys) <:+ m :: prior → ViewedEdges R src track (Machine.asStatements (R.code src)) u ys := by
      by_cases calls : ∀ n ∈ m :: prior, n.CallsOnly (R.code src)
      · have before := all_described known (pieces free) prior m ex none_ calls
        have so : DescribedSoFar (R := R) src env start received m prior :=
          ⟨ex, none_, fun n hn => (calls n hn).orLaunch,
            fun ms suffix_ => before ms (suffix_.trans (List.suffix_cons m prior))⟩
        obtain ⟨track, each⟩ := facts free m prior so
        exact ⟨track, viewed_of_facts so each⟩
      · have members : ∃ n ∈ m :: prior, ¬ n.CallsOnly (R.code src) := by
          simpa only [Classical.not_forall, Classical.not_imp, exists_prop] using calls
        exact given formed parts R w permits src env start received h free m prior
          ⟨ex, none_, members, fun ms suffix_ => all ms (suffix_.trans (List.suffix_cons m prior))⟩
    obtain ⟨inside, path⟩ := EdgeFacts.pathOn (Machine.asStatements (R.code src)) rules ex none_ each walk
    exact ⟨_, _, inside, inputs, path⟩

#print axioms piecesDescribe

end Kernel
