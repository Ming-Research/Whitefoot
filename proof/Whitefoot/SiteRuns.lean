module

public import Whitefoot.SitePoints
public import Whitefoot.SoloTable

/-! # The states before a member cover the arrivals that reach them [STATE-1, PAR-1]

`SiteRun` is a run over the code a member is judged on, whose states
`siteStatesOf` gives. Its edges are the steps of `siteActs`. A premise of an
edge speaks of that edge alone: the ordinary acts, the operands' values, the
results, what the transfer's form asks, and the cuts at its end. None says
that a state covers an arrival. `run_covered` concludes that every arrival
of the run is covered, from one valuation carried from the entry on.

The run keeps the loops it is in, the innermost first, with the state on
entering each and its last visit. The next visit of a header compares the
values of the entering state with those chosen at the last one. -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof StateProof.Extend QuotientProof

variable {src : Source}

/-- The state the table has at a point. -/
abbrev siteAt (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool) (p : SPt) :
    Option (SiteState src) := (siteStatesOf c derive).lookup p

/-- The states edges leave, each from its own point. -/
def edgeStates (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (inputs : List (SPt × List (Act (siteStateSetting src)))) : Option (List (SiteState src)) :=
  inputs.mapM fun (p, acts) => (siteAt c derive p).map fun st => siteActs st acts

/-- The states that go on to the next visit of a header. -/
def nextStates (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool) (q : SPt) :
    List (SiteState src) :=
  (SymCode.nextInputs c q).filterMap fun (p, acts) => (siteAt c derive p).map fun st => siteActs st acts

/-- A loop the run is in: its header, the state on entering it, and the last
visit of the header. -/
structure OpenLoop (src : Source) where
  point : SPt
  enter : SiteState src
  info : HeaderInfo
  at_ : ArrivalAt (siteStateSetting src)
  last : SValuation → Prop

/-- What the form of a header asks of the states around it. -/
structure HeaderFormed (derive : SiteState src → Obligation → Bool) (enter : SiteState src) (info : HeaderInfo)
    (nexts : List (SiteState src)) : Prop where
  formed : info.formedIn enter nexts = true
  kept : info.keptByNexts enter nexts = true
  every : ∀ t ∈ nexts, t.WellFormed = true
  apart : (headerValues _ derive enter info).bindingsApart (info.stated.flatMap Stated.names).eraseDups = true
  accepted : headerRejection derive info enter nexts = none

/-- What a visit of a header asks at an arrival with the state `input`, on
entering the loop or on going on with it. -/
structure VisitReads (row : List RowEntry) (alive : String → Prop) (derive : SiteState src → Obligation → Bool)
    (enter input batch : SiteState src) (info : HeaderInfo) (nexts : List (SiteState src))
    (a : ArrivalAt (siteStateSetting src)) (prior : SValuation → Prop) (reads : List Term) : Prop where
  summary : ∀ v, prior v → CoversUnder _ input a v → SummaryInputs _ enter input info v a
  available : ReadsAvailable _ (headerValues _ derive enter info) a info.stated (FromHeader enter input info a prior)
  held : ReadsHeld _ batch a reads
  sources : ∀ v, prior v → CoversUnder _ input a v →
    ReadSources _ batch v a (info.stated.flatMap Stated.readUses)
  cuts : ∀ v, prior v → CoversUnder _ input a v → ReferentVersions.HeaderCuts row alive enter input info nexts a v
  tracked : ClauseSelections (headerValues _ derive enter info) (HeaderInvariants.clauseNames info)
    (info.stated.flatMap Stated.readUses) (TracksSelection row alive (headerValues _ derive enter info))

/-- Where a member begins: the point it enters, the state there, its first
arrival and a valuation that covers it. Its run stays at the points `region`
holds of. -/
structure Entered (src : Source) where
  point : SPt
  state : SiteState src
  at_ : ArrivalAt (siteStateSetting src)
  prior : SValuation → Prop
  value : SValuation
  region : SPt → Prop

/-- A run over the code of a member, in the states of its own table. With no
`base` it begins at the function's entry, and else where the member does. At a
join it says that the member holds the point: what the other arms made is known
there from the member's judgment alone. -/
inductive RunFrom (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (row : List RowEntry) (alive : String → Prop) (id : ActId) (base : Option (Entered src)) :
    SPt → ArrivalAt (siteStateSetting src) → (SValuation → Prop) → List (OpenLoop src) → Prop
  | entry (q sig a) : q ∈ c.order → SymCode.into c q = .entry sig → EntryArrival _ sig a →
      (whole : base = none := by rfl) → RunFrom c derive row alive id base q a (fun _ => True) []
  | member (m) : base = some m → RunFrom c derive row alive id base m.point m.at_ m.prior []
  | step (p q acts st a b prior out loops) : q ∈ c.order → SymCode.into c q = .step p acts →
      siteAt c derive p = some st → RunFrom c derive row alive id base p a prior loops →
      SiteEdge row id st acts a b prior out → RunFrom c derive row alive id base q b out loops
  | join (q j fork fs inputs sts i p acts st a b prior out loops) : q ∈ c.order →
      SymCode.into c q = .join j fork inputs → siteAt c derive fork = some fs →
      edgeStates c derive inputs = some sts → joinFormed j fs sts = true →
      (∀ s ∈ sts, s.WellFormed = true) → (∀ s ∈ sts, s.knownRooted = true) →
      inputs[i]? = some (p, acts) → siteAt c derive p = some st → (siteActs st acts).namesJoin j = false →
      (∀ m, base = some m → m.region q) →
      RunFrom c derive row alive id base p a prior loops → SiteEdge row id st acts a b prior out →
      RunFrom c derive row alive id base q (joinArrival b j i)
        (fun w => ∃ v, out v ∧ CoversUnder _ (siteActs st acts) b v ∧ w = v.atJoin (siteActs st acts) b j i) loops
  | invariant (p q acts inv site st a b prior out loops) : q ∈ c.order →
      SymCode.into c q = .invariant p acts inv site → siteAt c derive p = some st →
      RunFrom c derive row alive id base p a prior loops → SiteEdge row id st acts a b prior out →
      (siteActs st acts).bindingsApart (Stated.rel inv.rel).names = true →
      ReadsAvailable _ (siteActs st acts) b [.rel inv.rel] out →
      ReadsHeld _ (siteActs st acts) b ((siteActs st acts).readsFor [.rel inv.rel]) →
      ClauseSelections (siteActs st acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
        (TracksSelection row alive (siteActs st acts)) →
      RunFrom c derive row alive id base q b (FromInput (siteActs st acts) b out) loops
  | returned (p q before info after st a a1 a2 b prior args out params result loops) : q ∈ c.order →
      SymCode.into c q = .continuation p before info after → siteAt c derive p = some st →
      RunFrom c derive row alive id base p a prior loops → SiteEdge row id st before a a1 prior args →
      info.formedIn (siteActs st before) = true →
      (∀ v, args v → CoversUnder _ (siteActs st before) a1 v →
        CallReturned _ (siteActs st before) info v a1 a2 params result ∧
        ReturnArgs _ (siteActs st before) info v params ∧ ReturnCuts row alive (siteActs st before) info v a1 a2) →
      ResultEntry _ info result →
      PostconditionsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history) →
      InvariantsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history) →
      SiteEdge row id (callContinuation _ (siteActs st before) info) after a2 b
        (FromCall (siteActs st before) info a1 a2 result.held args) out →
      RunFrom c derive row alive id base q b out loops
  | enter (p q acts info st a b prior out loops) : q ∈ c.order → SymCode.into c q = .header p acts info →
      siteAt c derive p = some st → RunFrom c derive row alive id base p a prior loops →
      SiteEdge row id st acts a b prior out →
      HeaderFormed derive (siteActs st acts) info (nextStates c derive q) →
      BinderHolds _ info (siteActs st acts) b false →
      ReadsHeld _ (siteActs st acts) b ((siteActs st acts).valueReads info.endpoints) →
      VisitReads row alive derive (siteActs st acts) (siteActs st acts) (baseBatchState (siteActs st acts) info) info
        (nextStates c derive q) b out ((baseBatchState (siteActs st acts) info).readsFor info.stated) →
      RunFrom c derive row alive id base q b (FromHeader (siteActs st acts) (siteActs st acts) info b out)
        (⟨q, siteActs st acts, info, b, FromHeader (siteActs st acts) (siteActs st acts) info b out⟩ :: loops)
  | next (p acts st a b prior out loop loops) : (p, acts) ∈ SymCode.nextInputs c loop.point →
      siteAt c derive p = some st → RunFrom c derive row alive id base p a prior (loop :: loops) →
      SiteEdge row id st acts a b prior out →
      UnwrittenKept _ loop.enter loop.info loop.at_ b → BinderHolds _ loop.info loop.enter b true →
      NextBinder loop.enter loop.info loop.at_ b → TookKept loop.enter loop.at_ b →
      VisitReads row alive derive loop.enter (siteActs st acts) (nextBatchState (siteActs st acts) loop.info) loop.info
        (nextStates c derive loop.point) b out
        ((nextBatchState (siteActs st acts) loop.info).readsFor loop.info.stated ++
          (nextBatchState (siteActs st acts) loop.info).valueReads loop.info.endpoints) →
      RunFrom c derive row alive id base loop.point b (FromHeader loop.enter (siteActs st acts) loop.info b out)
        ({ loop with at_ := b, last := FromHeader loop.enter (siteActs st acts) loop.info b out } :: loops)
  | leave (p a prior loop loops) : RunFrom c derive row alive id base p a prior (loop :: loops) →
      RunFrom c derive row alive id base p a prior loops
  | others (p a b prior loops) : RunFrom c derive row alive id base p a prior loops → b.entry = a.entry →
      b.place = a.place → b.took = a.took →
      (∀ st, siteAt c derive p = some st → ∀ v, prior v → CoversUnder _ st a v → Untouched _ st v a b) →
      RunFrom c derive row alive id base p b
        (fun v => prior v ∧ ∀ st, siteAt c derive p = some st → CoversUnder _ st a v) loops

/-- A run from the entry of the function. -/
abbrev SiteRun (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (row : List RowEntry) (alive : String → Prop) (id : ActId) :=
  RunFrom c derive row alive id none

/-! ## The loops a run is in -/

variable {c : SrcCode (siteStateSetting src)} {derive : SiteState src → Obligation → Bool}
  {row : List RowEntry} {alive : String → Prop} {id : ActId} {base : Option (Entered src)}

/-- A state on a member's path has the nodes of the state it began in, with
the values the member began with. -/
def Begun (base : Option (Entered src)) (s : SiteState src) (v : SValuation) : Prop :=
  ∀ m, base = some m → m.state.WellFormed = true ∧ (∀ n ∈ m.state.nodes, n ∈ s.nodes) ∧
    KeepsInputs m.state m.value v

theorem Begun.onward {s t : SiteState src} {v w : SValuation} (h : Begun base s v) (ws : s.WellFormed = true)
    (sub : ∀ n ∈ s.nodes, n ∈ t.nodes) (keeps : KeepsInputs s v w) : Begun base t w := by
  intro m eq
  obtain ⟨wf, inside, kept⟩ := h m eq
  exact ⟨wf, fun n hn => sub n (inside n hn),
    Identities.keeps_trans kept (Identities.keeps_down wf ws inside keeps)⟩

/-- The last visit of each loop the run is in, each seen from the state on
entering the loop inside it. -/
def Visited (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (row : List RowEntry) (alive : String → Prop) (base : Option (Entered src)) :
    List (OpenLoop src) → SiteState src → SValuation → Prop
  | [], s, v => Begun base s v
  | loop :: loops, s, v => ∃ u first initial,
      MeasuredHeader derive loop.enter loop.info (nextStates c derive loop.point) loop.at_ loop.last u ∧
      ReferentVersions.HeaderStart row alive loop.enter u first initial ∧ RowsTyped loop.enter u ∧
      WF loop.enter ∧ HeaderFormed derive loop.enter loop.info (nextStates c derive loop.point) ∧
      siteAt c derive loop.point = some (header _ derive loop.enter loop.info).readMeasures ∧
      (∀ n ∈ loop.enter.nodes, n ∈ s.nodes) ∧ KeepsInputs loop.enter u v ∧
      Visited c derive row alive base loops loop.enter u

/-- A transfer that keeps the values of its input keeps the visits. -/
theorem Visited.onward {loops : List (OpenLoop src)} {s t : SiteState src} {v w : SValuation}
    (h : Visited c derive row alive base loops s v) (ws : s.WellFormed = true) (sub : ∀ n ∈ s.nodes, n ∈ t.nodes)
    (keeps : KeepsInputs s v w) : Visited c derive row alive base loops t w := by
  cases loops with
  | nil => exact (show Begun base s v from h).onward ws sub keeps
  | cons loop loops =>
    obtain ⟨u, first, initial, seen, start, typed, wf, formed, look, inside, kept, rest⟩ := h
    exact ⟨u, first, initial, seen, start, typed, wf, formed, look, fun n hn => sub n (inside n hn),
      Identities.keeps_trans kept (Identities.keeps_down wf.wellFormed ws inside keeps), rest⟩

/-- In a loop too, the state has what the member began with. -/
theorem Visited.begun {loops : List (OpenLoop src)} {s : SiteState src} {v : SValuation}
    (h : Visited c derive row alive base loops s v) : Begun base s v := by
  induction loops generalizing s v with
  | nil => exact h
  | cons loop loops ih =>
    obtain ⟨_, _, _, _, _, _, wf, _, _, inside, kept, rest⟩ := h
    exact (ih rest).onward wf.wellFormed inside kept

/-! ## The state a transfer gives -/

/-- A point that has a state has what its transfer makes, in a code that lists no point twice. -/
theorem made_at (once : c.order.Nodup) {q : SPt} {t : SiteState src} (look : siteAt c derive q = some t)
    {into : Into (siteStateSetting src) SPt} (edge : SymCode.into c q = into) {raw : SiteState src}
    (made : siteTransferRule derive (fun d => siteAt c derive d) into = some raw) : t = raw.readMeasures := by
  have here := (SoloTable.stated_at c derive once look).2.1
  rw [edge] at here
  unfold siteTransfer at here
  exact Option.some.inj (here.symm.trans (congrArg (Option.map State.readMeasures) made))

private theorem joined_rule {j : String} {fork : SPt} {inputs : List (SPt × List (Act (siteStateSetting src)))}
    {fs : SiteState src} {sts : List (SiteState src)} (hf : siteAt c derive fork = some fs)
    (hs : edgeStates c derive inputs = some sts) :
    siteTransferRule derive (fun d => siteAt c derive d) (.join j fork inputs) = some (join _ j fs sts) := by
  change ((siteAt c derive fork).bind fun f => (edgeStates c derive inputs).bind fun xs =>
    some (join _ j f xs)) = _
  rw [hf, hs]
  rfl

/-- The state an edge back to a header leaves is among those the header goes on from. -/
theorem next_state {q p : SPt} {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    (mem : (p, acts) ∈ SymCode.nextInputs c q) (at_ : siteAt c derive p = some st) :
    siteActs st acts ∈ nextStates c derive q := by
  refine List.mem_filterMap.mpr ⟨(p, acts), mem, ?_⟩
  change (siteAt c derive p).map (fun st => siteActs st acts) = _
  rw [at_]
  rfl

/-! ## Coverage along the run -/

/-- A header needs a sound derivation only for its endpoint test
and its own batches. The back edges remain those of the original table. -/
def HeaderCheck (derive : SiteState src → Obligation → Bool) (enter : SiteState src)
    (info : HeaderInfo) (nexts : List (SiteState src)) : Prop :=
  ∃ check, DerivesSound (siteStateSetting src) check ∧
    headerValues _ derive enter info = headerValues _ check enter info ∧
    header _ derive enter info = header _ check enter info ∧ HeaderFormed check enter info nexts

/-- Only the two transfers that ask questions need a comparison.
Each may use a different derivation on its own input. -/
structure RunChecks (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool) : Prop where
  localStep : ∀ p q acts inv site st, q ∈ c.order → SymCode.into c q = .invariant p acts inv site →
    siteAt c derive p = some st →
    ∃ check, DerivesSound (siteStateSetting src) check ∧
      State.localInvariant derive (siteActs st acts) inv site = State.localInvariant check (siteActs st acts) inv site
  entering : ∀ p q acts info st, q ∈ c.order → SymCode.into c q = .header p acts info →
    siteAt c derive p = some st → HeaderFormed derive (siteActs st acts) info (nextStates c derive q) →
    HeaderCheck derive (siteActs st acts) info (nextStates c derive q)

theorem RunChecks.of_sound (sound : DerivesSound (siteStateSetting src) derive) : RunChecks c derive :=
  ⟨fun _ _ _ _ _ _ _ _ _ => ⟨derive, sound, rfl⟩,
   fun _ _ _ _ _ _ _ _ formed => ⟨derive, sound, rfl, rfl, formed⟩⟩

/-- A repeated visit uses the comparison at this loop's entrance.
Updating its last arrival leaves that comparison unchanged. -/
theorem RunFrom.header_check (checks : RunChecks c derive)
    {p a prior loops} (run : RunFrom c derive row alive id base p a prior loops) :
    ∀ l ∈ loops, HeaderCheck derive l.enter l.info (nextStates c derive l.point) := by
  induction run with
  | entry | member => simp
  | enter p q acts info st _ _ _ _ _ listed edge look _ _ formed _ _ _ ih =>
    intro l mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact checks.entering p q acts info st listed edge look formed
    · exact ih l rest
  | next _ _ _ _ _ _ _ loop _ _ _ _ _ _ _ _ _ _ ih =>
    intro l mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ih loop List.mem_cons_self
    · exact ih l (List.mem_cons_of_mem _ rest)
  | leave _ _ _ _ _ _ ih => exact fun l mem => ih l (List.mem_cons_of_mem _ mem)
  | _ => assumption

/-- One visit of a header, from the evidence of its input. -/
private theorem visit (rules : SiteRules src)
    {enter input batch : SiteState src} {info : HeaderInfo} {q : SPt} {b first : ArrivalAt (siteStateSetting src)}
    {out : SValuation → Prop} {v initial : SValuation} {reads : List Term}
    (comparison : HeaderCheck derive enter info (nextStates c derive q))
    (wf : WF enter) (formed : HeaderFormed derive enter info (nextStates c derive q))
    (here : SitePoint row alive input b out v) (typed : RowsTyped enter v)
    (asked : VisitReads row alive derive enter input batch info (nextStates c derive q) b out reads)
    (hist : LoopInput enter info (nextStates c derive q) input b v)
    (start : ReferentVersions.HeaderStart row alive enter v first initial)
    (look : siteAt c derive q = some (header _ derive enter info).readMeasures)
    {loops : List (OpenLoop src)} (rest : Visited c derive row alive base loops enter v) :
    ∃ z, SitePoint row alive (header _ derive enter info).readMeasures b (FromHeader enter input info b out) z ∧
      Visited c derive row alive base (⟨q, enter, info, b, FromHeader enter input info b out⟩ :: loops)
        (header _ derive enter info).readMeasures z := by
  obtain ⟨check, sound, valuesEq, headerEq, checked⟩ := comparison
  have available := asked.available
  have tracked := asked.tracked
  rw [valuesEq] at available tracked
  obtain ⟨z, seen, saved, keeps, values⟩ := hist.withValues rules.laws sound wf checked.every checked.formed
    checked.apart checked.accepted here.measured.input available checked.kept start here.values
    (asked.cuts v here.measured.input here.measured.covered) tracked
  rw [← headerEq] at values
  have raw := seen.raw
  rw [← headerEq] at raw
  have original : MeasuredHeader derive enter info (nextStates c derive q) b (FromHeader enter input info b out) z :=
    ⟨raw, seen.earlier⟩
  have nodes := (headerExtends _ derive rules.laws enter info _ wf.wellFormed formed.formed).2.2.2.2.1.1.1
  have same : z.took = v.took := original.raw.covered.1.trans here.measured.covered.1.symm
  have before := typed.took same
  have point : SitePoint row alive (header _ derive enter info) b (FromHeader enter input info b out) z :=
    ⟨original.raw, before.of_rows (RowsFrom.header derive enter info) original.raw.wf.wellFormed nodes, values⟩
  have more := readMeasures_more rules.laws original.raw.wf
  exact ⟨z, point.close rules, z, first, initial, original, saved, before, wf, formed, look,
    fun n hn => more.quiet.adds.nodes n (nodes n hn), fun _ _ => rfl,
    rest.onward wf.wellFormed (fun _ hn => hn) keeps⟩

/-- Coverage from comparisons at the questions of the actual code. -/
theorem run_covered_at (rules : SiteRules src) (once : c.order.Nodup)
    (checks : RunChecks c derive) {p : SPt} {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : RunFrom c derive row alive id base p a prior loops)
    (begun : ∀ m, base = some m → siteAt c derive m.point = some m.state ∧
      SitePoint row alive m.state m.at_ m.prior m.value) :
    ∀ s, siteAt c derive p = some s → ∃ v, SitePoint row alive s a prior v ∧
      Visited c derive row alive base loops s v := by
  induction run with
  | entry q sig a listed edge arr whole =>
    intro s here
    obtain ⟨v, point⟩ := SitePoint.entry (row := row) (alive := alive) rules arr
    obtain rfl := made_at once here edge (raw := stateAtEntry _ sig) rfl
    exact ⟨v, point, fun m eq => by rw [whole] at eq; cases eq⟩
  | member m eq =>
    intro s here
    obtain ⟨look, point⟩ := begun m eq
    obtain rfl := Option.some.inj (look.symm.trans here)
    refine ⟨m.value, point, fun k same => ?_⟩
    obtain rfl := Option.some.inj (eq.symm.trans same)
    exact ⟨point.measured.wf.wellFormed, fun _ hn => hn, fun _ _ => rfl⟩
  | step p q acts st a b prior out loops listed edge look _ taken ih =>
    intro s here
    obtain ⟨v, point, open_⟩ := ih st look
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    have more := readMeasures_more rules.laws next.measured.wf
    obtain rfl := made_at once here edge (raw := siteActs st acts) (by
      change (siteAt c derive p).map (fun st => siteActs st acts) = _
      rw [look]
      rfl)
    exact ⟨w, next.close rules, (open_.onward point.measured.wf.wellFormed sub keeps).onward
      next.measured.wf.wellFormed more.quiet.adds.nodes fun _ _ => rfl⟩
  | join q j fork fs inputs sts i p acts st a b prior out loops listed edge atFork states formed wfs rooted selected
      look fresh _ _ taken ih =>
    intro s here
    obtain ⟨v, point, open_⟩ := ih st look
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts states i _ selected
    change (siteAt c derive p).map (fun st => siteActs st acts) = some t at eq
    rw [look, Option.map_some, Option.some.injEq] at eq
    subst t
    obtain ⟨done, more, into⟩ := next.join rules formed wfs rooted place fresh
    obtain rfl := made_at once here edge (joined_rule atFork states)
    exact ⟨_, done,
      (open_.onward point.measured.wf.wellFormed sub keeps).onward next.measured.wf.wellFormed into more⟩
  | invariant p q acts inv site st a b prior out loops listed edge look _ taken apart available held tracked ih =>
    intro s here
    obtain ⟨v, point, open_⟩ := ih st look
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    obtain ⟨check, sound, same⟩ := checks.localStep p q acts inv site st listed edge look
    obtain ⟨z, done, kept, into⟩ := next.invariant rules sound site apart available held tracked
    rw [← same] at done into
    have more := readMeasures_more rules.laws done.measured.wf
    obtain rfl := made_at once here edge (raw := State.localInvariant derive (siteActs st acts) inv site) (by
      change ((siteAt c derive p).map (fun st => siteActs st acts)).map _ = _
      rw [look]
      rfl)
    exact ⟨z, done.close rules, ((open_.onward point.measured.wf.wellFormed sub keeps).onward
      next.measured.wf.wellFormed into kept).onward done.measured.wf.wellFormed more.quiet.adds.nodes fun _ _ => rfl⟩
  | returned p q before info after st a a1 a2 b prior args out params result loops listed edge look _ taken formed
      back res posts invs finish ih =>
    intro s here
    obtain ⟨v, point, open_⟩ := ih st look
    obtain ⟨u, called, keeps, sub⟩ := point.acts rules taken
    obtain ⟨done, passed, cuts⟩ := back u called.measured.input called.measured.covered
    obtain ⟨z, resumed, kept, into⟩ := called.returned rules formed done passed res posts invs cuts
    obtain ⟨w, next, last, inside⟩ := resumed.acts rules finish
    have more := readMeasures_more rules.laws next.measured.wf
    obtain rfl := made_at once here edge
      (raw := siteActs (callContinuation _ (siteActs st before) info) after) (by
        change ((siteAt c derive p).map (fun st => siteActs st before)).map _ = _
        rw [look]
        rfl)
    exact ⟨w, next.close rules,
      (((open_.onward point.measured.wf.wellFormed sub keeps).onward called.measured.wf.wellFormed into kept).onward
        resumed.measured.wf.wellFormed inside last).onward next.measured.wf.wellFormed
          more.quiet.adds.nodes fun _ _ => rfl⟩
  | enter p q acts info st a b prior out loops listed edge look _ taken formed binder ends asked ih =>
    intro s found
    obtain ⟨v, point, open_⟩ := ih st look
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    obtain ⟨hist, start⟩ := LoopInput.first (nexts := nextStates c derive q) next.measured next.values binder
      asked.summary ends asked.held asked.sources
    obtain rfl := made_at once found edge (raw := header _ derive (siteActs st acts) info) (by
      change ((siteAt c derive p).map (fun st => siteActs st acts)).map _ = _
      rw [look]
      rfl)
    obtain ⟨z, done, visited⟩ := visit rules
      (checks.entering p q acts info st listed edge look formed) next.measured.wf formed next next.typed asked hist start found
      (open_.onward point.measured.wf.wellFormed sub keeps)
    exact ⟨z, done, visited⟩
  | next p acts st a b prior out loop loops mem look before taken unchanged binder counts took asked ih =>
    intro s here
    obtain ⟨v, point, open_⟩ := ih st look
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    obtain ⟨u, first, initial, seen, start, typed, wf, formed, found, inside, kept, rest⟩ := open_
    obtain rfl := Option.some.inj (found.symm.trans here)
    have since : KeepsInputs loop.enter u w := Identities.keeps_trans kept
      (Identities.keeps_down wf.wellFormed point.measured.wf.wellFormed inside keeps)
    obtain ⟨hist, begun⟩ := seen.next start wf next.measured (next_state mem look) unchanged binder counts took
      asked.summary since asked.held asked.sources
    obtain ⟨z, done, visited⟩ := visit rules (before.header_check checks loop List.mem_cons_self) wf formed next
      (typed.kept took seen.raw.covered.1 next.measured.covered.1) asked hist begun found
      (rest.onward wf.wellFormed (fun _ hn => hn) since)
    exact ⟨z, done, visited⟩
  | leave p a prior loop loops _ ih =>
    intro s here
    obtain ⟨v, point, u, _, _, _, _, _, wf, _, _, inside, kept, rest⟩ := ih s here
    exact ⟨v, point, rest.onward wf.wellFormed inside kept⟩
  | others p a b prior loops _ start place took away ih =>
    intro s here
    obtain ⟨v, point, open_⟩ := ih s here
    have same := point.others rules start place took (away s here v point.measured.input point.measured.covered)
    exact ⟨v, ⟨⟨same.measured.wf, ⟨same.measured.input, fun st look => by
      obtain rfl := Option.some.inj (here.symm.trans look)
      exact point.measured.covered⟩, same.measured.stores, same.measured.covered, same.measured.typed,
      same.measured.holds, same.measured.carried⟩, same.typed, same.values⟩, open_⟩

/-- Every arrival of a run is covered by the state the table has at its
point, under a valuation carried from where the run began. Its premises are
those of the run's own edges, the laws of the setting, that the code lists no
point twice, that the derivation the code uses is sound and, of a run that
begins at a member, that the state there covers the member's first arrival. -/
theorem run_covered (rules : SiteRules src) (once : c.order.Nodup)
    (sound : DerivesSound (siteStateSetting src) derive) {p : SPt} {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : RunFrom c derive row alive id base p a prior loops)
    (begun : ∀ m, base = some m → siteAt c derive m.point = some m.state ∧
      SitePoint row alive m.state m.at_ m.prior m.value) :
    ∀ s, siteAt c derive p = some s → ∃ v, SitePoint row alive s a prior v ∧
      Visited c derive row alive base loops s v := by
  exact run_covered_at rules once (.of_sound sound) run begun

/-- An inhabited output constraint witnesses each action, even when
the hypotheses about choosing the next batch would otherwise be vacuous. -/
theorem Performs.choices {s : SiteState src} {acts : List (Act (siteStateSetting src))}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop}
    (run : Performs s acts a b prior out) (done : ∃ v, out v) :
    b.took = a.took ∧ ∃ u, prior u := by
  induction run with
  | nil => exact ⟨rfl, done⟩
  | cons _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨same, _, u, _, input, _, _, acted, _⟩ := ih done
    exact ⟨same.trans (act_keepsTook acted), u, input⟩
  | known _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨same, _, fromAct, _⟩ := ih done
    obtain ⟨u, _, input, _, _, acted, _⟩ := fromAct
    exact ⟨same.trans (act_keepsTook acted), u, input⟩

/-- Every node present at entry survives to the input of each join.
A join can therefore never overwrite a choice that node reads. -/
theorem RunFrom.choice {p : SPt} {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : RunFrom c derive row alive id base p a prior loops)
    (done : ∃ v, prior v) (m : Entered src) (atEntry : base = some m) (x : String)
    (named : ∃ node ∈ m.state.nodes, node.namesJoin x = true)
    (rules : SiteRules src) (once : c.order.Nodup) (checks : RunChecks c derive)
    (begun : ∀ e, base = some e → siteAt c derive e.point = some e.state ∧
      SitePoint row alive e.state e.at_ e.prior e.value) :
    a.took x = m.at_.took x := by
  induction run with
  | entry _ _ _ _ _ _ whole => simp [whole] at atEntry
  | member _ eq =>
    obtain rfl := Option.some.inj (eq.symm.trans atEntry)
    rfl
  | step _ _ _ _ _ _ _ _ _ _ _ _ _ edge ih =>
    obtain ⟨same, prev⟩ := edge.run.choices done
    rw [same]
    exact ih prev
  | join _ j _ _ _ _ i _ _ st _ b _ _ _ _ _ _ _ _ _ _ _ look fresh _ before edge ih =>
    obtain ⟨_, v, input, _⟩ := done
    obtain ⟨same, prev⟩ := edge.run.choices ⟨v, input⟩
    have ne : x ≠ j := by
      intro eq
      subst j
      obtain ⟨node, mem, used⟩ := named
      obtain ⟨_, point, visits⟩ := run_covered_at rules once checks before begun st look
      have sub := (visits.begun m atEntry).2.1
      have present := performs_nodes rules.laws edge.run point.measured.wf.wellFormed node (sub node mem)
      exact Bool.false_ne_true (((namesJoin_parts fresh).2.2 node present).symm.trans used)
    change (if x == j then some i else b.took x) = _
    rw [beq_eq_false_iff_ne.mpr ne, same]
    exact ih prev
  | invariant _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ edge _ _ _ _ ih =>
    obtain ⟨_, v, input, _⟩ := done
    obtain ⟨same, prev⟩ := edge.run.choices ⟨v, input⟩
    rw [same]
    exact ih prev
  | returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ edge _ back _ _ _ finish ih =>
    obtain ⟨last, _, fromInput, _⟩ := finish.run.choices done
    obtain ⟨v, input, covered, _⟩ := fromInput
    obtain ⟨same, prev⟩ := edge.run.choices ⟨v, input⟩
    have middle := (back v input covered).1.1.2.2.1
    rw [last, middle, same]
    exact ih prev
  | enter _ _ _ _ _ _ _ _ _ _ _ _ _ _ edge _ _ _ _ ih
  | next _ _ _ _ _ _ _ _ _ _ _ _ edge _ _ _ _ _ ih =>
    obtain ⟨_, v, input, _⟩ := done
    obtain ⟨same, prev⟩ := edge.run.choices ⟨v, input⟩
    rw [same]
    exact ih prev
  | leave _ _ _ _ _ _ ih => exact ih done
  | others _ _ _ _ _ _ _ _ same _ ih =>
    obtain ⟨v, input, _⟩ := done
    rw [same]
    exact ih ⟨v, input⟩

#print axioms Performs.choices
#print axioms RunFrom.choice

end Kernel.SiteSteps
