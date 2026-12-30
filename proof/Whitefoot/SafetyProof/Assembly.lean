import Whitefoot.SafetyProof.PrefixFrames
import Whitefoot.CallProof.Progress
import Whitefoot.SafetyProof.Calls

/-! # Conditional construction of the safety statements

Each input chooses one reading. Only the downstream chapter consumers
see a proof of race freedom over all executions. -/

namespace Kernel.SafetyAssembly
open PrefixInduction ReadyArrivalsProof

namespace Input
variable {R : Reader} (i : Input R) (d : Reading R)

structure Static : Prop where
  views : letI := R.bodyTypes i.src;
          ViewPremises (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
            (R.nodeStates i.src) d.views
  nodes : CallNodesRealized i.code (R.functions i.src) (i.calls d)
  structural : ControlCellsStructural i.code (R.functions i.src) (i.calls d)
  members : MembersRealized i.code (R.functions i.src) (i.calls d)
  cells : letI := R.bodyTypes i.src;
          CellsMatchTypes (R.cells i.src) d.variant d.okTag d.errTag
  paths : letI := R.bodyTypes i.src;
          PathsResolveByStep (R.functions i.src) (i.calls d)
  lawful : ∀ fn j, LawfulCells (R.nodeStates i.src fn j).tc
  written : letI := R.bodyTypes i.src;
            ∀ f ∈ R.functions i.src, f.boundary.NamesNoSummary
  made : letI := R.bodyTypes i.src;
         EntryCallMade i.code (R.functions i.src) (i.calls d) d.entry
  opens : letI := R.bodyTypes i.src;
          OpensOnlyWhereWaiting (R.functions i.src) (i.calls d)
  unkeyed : letI := R.bodyTypes i.src;
            CoversUnkeyed (R.functions i.src) (i.calls d)
  runs : RunsAgree d.views d.nodes.node (i.calls d) d.ownVal
  listed : ∀ pt k j, d.nodes pt = some (k, j) → k < (R.bodies i.src).length
  places : RowsNameTheirPlaces (P := SourcePt) i.code i.env
  tellsWaits : ViewsTellWaits (R.code i.src) (R.views i.src)
  callsWait : CallsDeclareWaits (R.code i.src).base.params (R.code i.src).base.source = true
  words : WordCallsAreTold i.code i.env (R.judges i.src) (R.views i.src)
  permitted : SitesPermitted (R.code i.src)
  sites : SitesFormed (R.code i.src)
  membersAt : ViewsHaveTheirMembers (R.code i.src) (R.judges i.src) (R.views i.src)
  launchCells : CellsStandForThemselves i.code i.env (R.views i.src) (launchDenotes (i.view d))
  names : ReaderNames (R.code i.src).base.params (R.code i.src).base.source
  grounds : Grounds i.code i.env (R.judges i.src) (i.view d)

variable {i d}

theorem Static.basis (s : i.Static d) : i.Basis d := by
  letI := R.bodyTypes i.src
  exact prefixCallBasis d.witness i.base i.accepts d.entry s.nodes s.structural s.members
    s.views.agree s.views.constArgs s.paths s.lawful s.written s.made s.opens s.unkeyed s.runs s.listed

theorem Static.siteInputs (s : i.Static d)
    (texts : ReaderTexts (R.code i.src).base.params (R.code i.src).base.source) :
    SiteInputs i.code i.env (R.judges i.src) (i.view d) := by
  obtain ⟨_, _, typed, _⟩ := i.base.entry.2.typed
  have waits := WaitsAreInTheView.of_parts i.code i.env (R.judges i.src) (R.views i.src)
    (siteCode_membersWaitAsTold (c := i.code) (ty := R.typing i.src)
      ⟨i.accepts.contexts, s.sites, texts, s.permitted.membersStayInRegion, s.callsWait⟩ s.tellsWaits) s.words
  exact ⟨permittedLaunches_started i.base.choice, s.sites, s.membersAt, s.launchCells, waits,
    s.places, s.names, typed.callerPlain⟩

/-- Keep the exact prior list for source arrivals. The incoming race
evidence also excludes a member wait before any next turn is chosen. -/
theorem atHistory (i : Input R) (d : Reading R) (basis : i.Basis d) (h : i.Local d i.sourceStore)
    (covered : StepStaysCovered)
    (sites : OrderedSites i.code i.env (R.judges i.src) (i.view d) (i.Done d i.sourceStore))
    {m xs} (ex : Execution i.code i.env (m :: xs)) (none : NoneTaken m) :
    i.Done d i.sourceStore m xs ∧ Finished i.code i.env (R.judges i.src) (i.view d) m ∧ ∀ s, ¬ MemberWaits i.code m s :=
  orderedHistoryWithWaits sites (h.rules basis covered sites.formed) ex none

/-- Prefix API for the same witness and started code, without a premise
about later launches or the rest of the execution. -/
theorem atMachine (basis : i.Basis d) (h : i.Local d i.sourceStore) (covered : StepStaysCovered)
    (sites : OrderedSites i.code i.env (R.judges i.src) (i.view d) (i.Done d i.sourceStore))
    (m : Machine SourcePt) (reach : Reaches i.code i.env (Machine.start i.code) m) (none : NoneTaken m) :
    Histories i.code i.env (i.Done d i.sourceStore) m ∧ HandlesCountedIn m ∧ ¬ Race m.trace ∧ HandlesInOrder m := by
  obtain ⟨hist, now⟩ := h.reached basis covered sites m reach none
  exact ⟨hist, now.count, now.order⟩

variable (i d)

/-- The rest of realization. The running rows come from the history. -/
structure Formation : Prop where
  activation : ∀ a, PointReading.act (Code.entry (P := SourcePt) i.code) a = a
  returns : entryReturnsOne (R.bodies i.src) = true
  cuts : RaceFreeRuns i.code i.env →
    CutEntriesApart i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src) d.nodes d.ownVal
  creations : RaceFreeRuns i.code i.env →
    CreationsWalkTheirType i.code i.env (R.cells i.src) (R.bodies i.src) d.nodes
  host : RaceFreeRuns i.code i.env →
    HostValuesFit i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src) d.nodes d.ownVal
  captures : RaceFreeRuns i.code i.env →
    CapturesKept i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src) d.nodes d.ownVal

structure Effects : Prop where
  afterOverlap : RaceFreeRuns i.code i.env →
    OwnershipStopsIn i.code i.env MembersOverlapped
  counted : RaceFreeRuns i.code i.env →
    RangesCounted (P := SourcePt) i.code i.env
  constants : constantsHeld (R.cells i.src) (R.bodies i.src)
    (Machine.start i.code : Machine SourcePt).store = true
  attempts : RaceFreeRuns i.code i.env → RowsAttemptTheirNode (i.real d)
  borrows : RaceFreeRuns i.code i.env →
    BorrowsFollowTheirNode i.src (i.real d)
  headers : RaceFreeRuns i.code i.env → HeadersMatchTheirStatements (i.real d)
  named : programPlacesNamed (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true
  invariantReads : InvariantReadsListed (R.symbolic i.src) (R.stateAt i.src) (R.source i.src).fns d.nodes (R.bodies i.src)
  certifiedSteps : CertifiedStepsWritten (R.stateParams i.src) (R.source i.src).fns (R.certified i.src)
  states : readOnlyStatesKept (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true
  results : resultsReceived (R.cells i.src) (R.bodies i.src) = true
  owners : programReleasesOwners (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true
  copies : RaceFreeRuns i.code i.env → ReturnedCopiesOwnNothing (i.real d)
  handles : RaceFreeRuns i.code i.env → RowsKeepHandles (i.real d)
  quiet : RaceFreeRuns i.code i.env → HostValuesHoldNoHandle (i.real d)
  walks : RaceFreeRuns i.code i.env → ExitsWalkTheirType (i.real d)
  starts : RaceFreeRuns i.code i.env → StartsWalkTheirType (i.real d)
  edges : RaceFreeRuns i.code i.env → EdgeInputs (i.real d)
  waits : ∃ waits, WaitsFormed waits (R.bodies i.src)
  contents : RaceFreeRuns i.code i.env → StateContentsFit (i.real d)
  types : RaceFreeRuns i.code i.env → RowsKeepHandleTypes (i.real d)
  literals : literalsWithoutHandles (R.bodies i.src) = true

/-- Each access evidence producer receives the same trace cut. -/
def AtCut (P : (Nat → Event) → Nat → Prop) : Prop :=
  ∀ ms p, RunTo i.code i.env ms p →
    CallProof.MemberEndpoint i.code i.env (R.judges i.src) (i.view d) (ms p) →
    ∀ before last, CallProof.TraceCut (ms p) before last → P ms p

/-- Negative control for unrenamed member reads. -/
abbrev rawStore (m : Event) := m.store

structure Members : Prop where
  cells : CallProof.CellsAtLaunch i.code i.env (i.view d)
  row : letI := R.bodyTypes i.src;
        i.AtCut d (CallProof.RowPremises (R.functions i.src) i.code (i.calls d) i.env)
  states : i.AtCut d fun ms p => ∀ q, q ≤ p → PassedStatesHeldAt i.code i.env (i.calls d) ms q
  other : letI := R.bodyTypes i.src;
          i.AtCut d (CallProof.LayerStep false (R.functions i.src) i.code i.env (i.calls d) (i.view d))
  calls : letI := R.bodyTypes i.src;
          i.AtCut d (CallProof.CallLocal (R.functions i.src) i.code i.env (i.calls d) (i.view d))
  copies : letI := R.bodyTypes i.src;
    ∀ call, i.AtCut d (CallProof.CopyLocal call (R.functions i.src) i.code i.env (i.calls d) (i.view d))
  reserved : i.AtCut d (CallProof.ReservedCells i.code i.env)
  joint : i.AtCut d fun ms p => ∀ j st g xs cs next y k,
    CallProof.MemberLaunch i.code i.env ms p j st g xs cs next y k →
    ¬ Race (ms j).trace → Physical.PlainJoint (launchDenotes (i.view d) (ms j) g) k.index
  reduces : ReductionsAreDefined (P := SourcePt) i.code i.env
  taken : TakenRules i.code i.env (R.judges i.src) (i.view d) (i.Done d i.sourceStore)

/-- Per-step inputs for #2371 and #2327. The selected pair is for the
current frame, including the first frame resumed after a hand-back. -/
structure OrderedInputs : Prop where
  access : ∀ ms n, RunTo i.code i.env ms n → NoneTaken (ms n) →
    i.Done d i.sourceStore (ms n) (prior ms n) →
    ∀ s st f, RunningFrame i.code i.env (ms n) s st f →
      MemberOwnership.Homes (ms n) f ∧
      ∃ ok D C u, MemberOwnership.Rows i.code (ms n) st f ok D C u ∧
        (∀ why ctl, D why ctl → stuckOwner why ≠ some .ownership) ∧
        ∀ row now es, RowPrefix st.reach u (i.sourceStore (ms n)) row now es →
          MemberOwnership.Available st.reach now row
  other : ∀ ms n, RunTo i.code i.env ms n → NoneTaken (ms n) →
    i.Done d i.sourceStore (ms n) (prior ms n) → OtherOwnershipSites i.code i.env (ms n)

theorem OrderedInputs.checks {i : Input R} {d : Reading R} (inputs : i.OrderedInputs d)
    {ms n} (run : RunTo i.code i.env ms n) (limit : NoneTaken (ms n))
    (done : i.Done d i.sourceStore (ms n) (prior ms n)) : OrderedChecks i.code i.env (ms n) := by
  refine ⟨?_, inputs.other ms n run limit done⟩
  intro s st f running why stop
  obtain ⟨homes, _, _, _, _, pair, refusal, access⟩ := inputs.access ms n run limit done s st f running
  have turn : MemberOwnership.Turn i.code i.env ms n s st f := ⟨run, ⟨running, limit⟩, homes⟩
  exact done.rowProgress turn pair refusal (fun _ _ => access) stop

structure Stops : Prop where
  ordered : i.OrderedInputs d
  source : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m → i.Done d i.sourceStore m xs →
    ∀ s why, RunsSource (R := R) i.src m s →
      stepStrand i.code i.env m s = .stop (.stuck why) → stuckOwner why ≠ some .operations
  supplied : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m → i.Done d i.sourceStore m xs →
    SuppliedEntered (R := R) i.src i.env i.start m
  overlapped : RaceFreeRuns i.code i.env → ∀ m xs, Execution i.code i.env (m :: xs) → MembersOverlapped m →
    ∀ s why, stepStrand i.code i.env m s = .stop (.stuck why) → stuckOwner why ≠ some .operations
  modeled : ∀ m s why, Reaches i.code i.env (Machine.start i.code) m →
    stepStrand i.code i.env m s = .stop (.stuck why) → stuckOwner why ≠ some .unmodeled

structure RowInputs : Prop where
  formed : SourceFormed (R.code i.src).base.params (R.code i.src).base.source
  typed : SourceTyped d.types (R.code i.src) (R.cells i.src) (R.answers i.src) (R.bodies i.src)
    d.nodes (R.functions i.src) (R.layout i.src).site
  references : referencesFormed (R.bodies i.src) d.types.runs (Code.entryStart (P := SourcePt) i.code).args = true
  parameters : ParameterRunsRead d.witness i.src
  destinations : RaceFreeRuns i.code i.env → DestinationsRealized i.code i.env (R.functions i.src) (i.calls d)
  arguments : RaceFreeRuns i.code i.env → ValueArgsRealized i.code i.env (R.functions i.src) (i.calls d)

variable {i d}

theorem chapters (covered : StepStaysCovered) (s : i.Static d) (h : i.Local d i.sourceStore)
    (f : i.Formation d) (a : i.Effects d) (b : i.Members d) (t : i.Stops d) (r : i.RowInputs d) :
    ChapterPremises d.witness i.src i.env i.start i.base.entry.2.formed := by
  letI := R.bodyTypes i.src
  have sites := s.siteInputs h.texts
  have rules := h.rules s.basis covered s.sites
  have ordered := fun m xs (run : Execution i.code i.env (m :: xs)) (none : NoneTaken m) =>
    (orderedHistory (sites.orderedSites s.grounds) rules run none).1
  have all (m : Event) (reach : Reaches i.code i.env (Machine.start i.code) m) :
      Finished i.code i.env (R.judges i.src) (i.view d) m := by
    obtain ⟨xs, ex⟩ := execution_of_reaches reach
    exact fullHistory sites s.grounds rules b.taken ex
  have unmapped (never : LaunchesNone i.code i.env) (m : Event)
      (reach : Reaches i.code i.env (Machine.start i.code) m) :
      ∀ st ∈ m.strands, ∀ frame ∈ st.frames, frame.point.inside = none := by
    intro st mem frame frameMem
    have bare := barePoints (c := i.code) (sourceJudged i.accepts) s.sites
      (sitesFollow_of_formed s.sites) h.texts h.once reach
      (fun u _ => PlainPoints.launchFree_of_none never u) st mem frame frameMem
    rcases bare with plain | ⟨_, _, launched, _⟩
    · simp [SourcePt.inside, plain]
    · simp [SourcePt.inside, launched]
  have rows (never : LaunchesNone i.code i.env) : ∀ m, NoneTaken m →
      RowsRealize i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src) d.nodes d.ownVal m := by
    intro m none strand st frame rest running stack
    obtain ⟨xs, ex⟩ := execution_of_reaches running.1
    have evidence := (ordered m xs ex none).rows (unmapped never m running.1) fun _ _ _ run =>
      plainPoints_running (c := i.code) (sourceJudged i.accepts) s.sites (sitesFollow_of_formed s.sites)
        h.texts h.once (fun u _ => PlainPoints.launchFree_of_none never u)
        (PlainPoints.launchFree_of_none never m) run
    exact rowEvidence_iff.mp evidence strand st frame rest running stack
  have answers (never : LaunchesNone i.code i.env) :
      ProvesHolds i.code i.env (R.cells i.src) (R.answers i.src) d.nodes d.ownVal := by
    intro m none strand st frame k j running
    obtain ⟨xs, ex⟩ := execution_of_reaches running.1
    have done := ordered m xs ex none
    have atFrame := done.answersIn done.answers.changed
    have same : i.sourceStore m = m.store := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨u, hu, g, hg, inside⟩ := i.changedMember diff
      exact inside (unmapped never m running.1 u hu g hg)
    rw [same] at atFrame
    exact atFrame strand st frame k j running
  refine {
    ownership := {
      views := s.views
      ordered := by
        intro m xs ex limit
        obtain ⟨ms, run, last, hist⟩ := indexed ex
        have done := ordered m xs ex limit
        rw [← last] at limit done ⊢
        have same : i.Done d i.sourceStore (ms xs.length) (prior ms xs.length) := by
          rw [hist]
          exact done
        exact t.ordered.checks run limit same
      realizes := fun free never => ⟨h.initial.program, h.initial.names, ⟨h.initial.entry, f.activation⟩, ⟨h.initial.received.realized h.initial.stack, f.returns⟩,
        rows never, f.cuts free, ⟨f.creations free, f.host free⟩, f.captures free, h.initial.cells⟩
      holds := fun _ => answers
      afterOverlap := a.afterOverlap
      counted := a.counted
      constants := a.constants
      attempts := a.attempts
      borrows := a.borrows
      headers := a.headers
      named := a.named
      invariantReads := a.invariantReads
      certifiedSteps := a.certifiedSteps
      states := a.states
      results := a.results
      owners := a.owners
      copies := a.copies
      handles := a.handles
      quiet := a.quiet
      walks := a.walks
      starts := a.starts
      edges := a.edges
      waits := a.waits
      contents := a.contents
      types := a.types
      literals := a.literals }
    calls := ⟨fun free => ⟨s.nodes, r.destinations free, r.arguments free⟩, s.structural, s.members, s.cells⟩
    states := {
      laws := h.laws
      sound := h.sound
      ordered := h.ordered
      inOrder := {
        describes := fun _ m xs ex none => (ordered m xs ex none).describes
        stops := fun _ m xs ex none _ => t.source m xs ex none (ordered m xs ex none) }
      supplied := fun _ m xs ex none => t.supplied m xs ex none (ordered m xs ex none)
      overlapped := t.overlapped }
    contexts := {
      own7 := s.grounds.own
      facts := fun m frame launch => (all m launch.reached).facts frame launch
      apart := s.grounds.apart
      spared := s.grounds.words
      launchCells := b.cells
      members := fun ms p run endpoint before last cut =>
        ⟨b.row ms p run endpoint before last cut, b.states ms p run endpoint before last cut,
          b.other ms p run endpoint before last cut, b.calls ms p run endpoint before last cut,
          b.copies true ms p run endpoint before last cut, b.copies false ms p run endpoint before last cut,
          b.reserved ms p run endpoint before last cut, b.joint ms p run endpoint before last cut⟩
      places := s.places
      tellsWaits := s.tellsWaits
      callsWait := s.callsWait
      words := s.words
      counted := fun _ _ _ _ _ _ u through => (all u through.1).count
      permitted := s.permitted
      sites := s.sites
      views := s.membersAt
      cells := s.launchCells
      names := s.names
      reduces := b.reduces }
    rows := ⟨r.formed, r.typed, r.references, r.parameters, t.modeled, h.texts, h.once⟩ }

end Input

/-- The two hypotheses of the chapter split are kept downstream of
the prefix argument. A taken run also needs facts about its earlier part. -/
def Schedule {R : Reader} (i : Input R) (taken : Bool) : Prop :=
  if taken then
    ∃ m : Machine SourcePt, Reaches i.code i.env (Machine.start i.code) m ∧ MembersOverlapped m
  else
    ∀ m : Machine SourcePt, Reaches i.code i.env (Machine.start i.code) m → NoneTaken m

def OnLaunch (taken : Bool) (P : ∀ {R : Reader}, Input R → Witness R → Prop) : Prop :=
  ∀ {R : Reader} (i : Input R) (w : Witness R), ChapterPremises w i.src i.env i.start i.base.entry.2.formed →
    RaceFreeRuns i.code i.env → ¬ LaunchesNone i.code i.env → Schedule i taken → P i w

structure LaunchParts (taken : Bool) : Prop where
  typing : OnLaunch taken fun i _ => StopsExcluded (P := SourcePt) i.code i.env .typing
  values : OnLaunch taken fun {R} i w =>
    ValuesWellTyped (R.cells i.src) i.code (R.functions i.src) (w.realization i.src) i.env
  statements : OnLaunch taken fun i _ => StatementsAreDefined (P := SourcePt) i.code i.env
  guards : OnLaunch taken fun i _ => GuardsAreDefined (P := SourcePt) i.code i.env

theorem LaunchParts.combine {taken : Bool} (p : LaunchParts taken) :
    OnLaunch taken (fun i w => LaunchedRunFacts w i.src i.env i.start i.base.entry.2.formed) :=
  fun i w h free some_ mode =>
    ⟨p.typing i w h free some_ mode, p.values i w h free some_ mode,
     p.statements i w h free some_ mode, p.guards i w h free some_ mode⟩

/-- Keep the chapter witness universal, including the map used to type
the exact frame at each dispatch. Ordered ownership alone gives no tape. -/
structure OrderedLaunchParts : Prop where
  reads : OnLaunch false fun {R} i w =>
    ReadsWithReturns i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src)
      w.nodeOf w.types.runs (R.functions i.src) (R.layout i.src).site
  statements : OnLaunch false fun i _ => StatementsAreDefined (P := SourcePt) i.code i.env
  guards : OnLaunch false fun i _ => GuardsAreDefined (P := SourcePt) i.code i.env

theorem OrderedLaunchParts.parts (p : OrderedLaunchParts) (rows : TypedRowsEnd) : LaunchParts false where
  typing := fun i w h free launched mode =>
    typingStopsWithReturns rows h.rows.typed (p.reads i w h free launched mode)
  values := fun i w h free launched mode =>
    valuesWithReturns rows h.rows.typed (p.reads i w h free launched mode) (h.calls.realizes free) rfl
  statements := p.statements
  guards := p.guards

theorem inOrder (p : LaunchParts false) : InOrderGroupsGiveFacts :=
  fun _ src permits env start base w accepts =>
    p.combine ⟨src, permits, env, start, base, accepts⟩ w

theorem afterOverlap (p : LaunchParts true) : OverlappedGroupsGiveFacts :=
  fun _ src permits env start base w accepts =>
    p.combine ⟨src, permits, env, start, base, accepts⟩ w

structure Pieces (R : Reader) (read : Input R → Reading R) : Prop where
  covered : StepStaysCovered
  typed : TypedRowsEnd
  ordered : OrderedLaunchParts
  taken : LaunchParts true
  static : ∀ i : Input R, i.Static (read i)
  history : ∀ i : Input R, i.Local (read i) i.sourceStore
  formation : ∀ i : Input R, i.Formation (read i)
  effects : ∀ i : Input R, i.Effects (read i)
  members : ∀ i : Input R, i.Members (read i)
  stops : ∀ i : Input R, i.Stops (read i)
  rows : ∀ i : Input R, i.RowInputs (read i)

variable {R : Reader} {read : Input R → Reading R}

theorem safetyAt (p : Pieces R read) (i : Input R) :
    R.NeverStuckAt i.src i.env i.start ∧ R.FactsHoldAt i.src i.env i.start ∧ R.RaceFreeAt i.src i.env i.start := by
  have chapters := Input.chapters p.covered (p.static i) (p.history i) (p.formation i)
    (p.effects i) (p.members i) (p.stops i) (p.rows i)
  exact chaptersGiveSafety ownershipStepsProgress CallProof.callStepsProgress p.covered HolderOrder.chapterTwelveRaceFree
    p.typed (inOrder (p.ordered.parts p.typed)) (afterOverlap p.taken) R i.src i.permits i.env i.start i.base
    i.accepts ⟨(read i).witness, chapters⟩

theorem neverStuck (p : Pieces R read) : R.NeverStuck :=
  fun src accepted permits env start base => (safetyAt p ⟨src, permits, env, start, base, accepted⟩).1

theorem factsHold (p : Pieces R read) : R.FactsHold :=
  fun src accepted permits env start base => (safetyAt p ⟨src, permits, env, start, base, accepted⟩).2.1

theorem raceFree (p : Pieces R read) : R.RaceFree :=
  fun src accepted permits env start base => (safetyAt p ⟨src, permits, env, start, base, accepted⟩).2.2

end Kernel.SafetyAssembly
