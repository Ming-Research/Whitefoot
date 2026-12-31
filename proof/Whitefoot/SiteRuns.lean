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

/-- A run over the code of a member, in the states of its own table. -/
inductive SiteRun (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (row : List RowEntry) (alive : String → Prop) (id : ActId) :
    SPt → ArrivalAt (siteStateSetting src) → (SValuation → Prop) → List (OpenLoop src) → Prop
  | entry (q sig a) : q ∈ c.order → SymCode.into c q = .entry sig → EntryArrival _ sig a →
      SiteRun c derive row alive id q a (fun _ => True) []
  | step (p q acts st a b prior out loops) : q ∈ c.order → SymCode.into c q = .step p acts →
      siteAt c derive p = some st → SiteRun c derive row alive id p a prior loops →
      SiteEdge row id st acts a b prior out → SiteRun c derive row alive id q b out loops
  | join (q j fork fs inputs sts i p acts st a b prior out loops) : q ∈ c.order →
      SymCode.into c q = .join j fork inputs → siteAt c derive fork = some fs →
      edgeStates c derive inputs = some sts → joinFormed j fs sts = true →
      (∀ s ∈ sts, s.WellFormed = true) → (∀ s ∈ sts, s.knownRooted = true) →
      inputs[i]? = some (p, acts) → siteAt c derive p = some st → (siteActs st acts).namesJoin j = false →
      SiteRun c derive row alive id p a prior loops → SiteEdge row id st acts a b prior out →
      SiteRun c derive row alive id q (joinArrival b j i)
        (fun w => ∃ v, out v ∧ CoversUnder _ (siteActs st acts) b v ∧ w = v.atJoin (siteActs st acts) b j i) loops
  | invariant (p q acts inv site st a b prior out loops) : q ∈ c.order →
      SymCode.into c q = .invariant p acts inv site → siteAt c derive p = some st →
      SiteRun c derive row alive id p a prior loops → SiteEdge row id st acts a b prior out →
      (siteActs st acts).bindingsApart (Stated.rel inv.rel).names = true →
      ReadsAvailable _ (siteActs st acts) b [.rel inv.rel] out →
      ReadsHeld _ (siteActs st acts) b ((siteActs st acts).readsFor [.rel inv.rel]) →
      ClauseSelections (siteActs st acts) (Stated.rel inv.rel).names (Stated.rel inv.rel).readUses
        (TracksSelection row alive (siteActs st acts)) →
      SiteRun c derive row alive id q b (FromInput (siteActs st acts) b out) loops
  | returned (p q before info after st a a1 a2 b prior args out params result loops) : q ∈ c.order →
      SymCode.into c q = .continuation p before info after → siteAt c derive p = some st →
      SiteRun c derive row alive id p a prior loops → SiteEdge row id st before a a1 prior args →
      info.formedIn (siteActs st before) = true →
      (∀ v, args v → CoversUnder _ (siteActs st before) a1 v →
        CallReturned _ (siteActs st before) info v a1 a2 params result ∧
        ReturnArgs _ (siteActs st before) info v params ∧ ReturnCuts row alive (siteActs st before) info v a1 a2) →
      ResultEntry _ info result →
      PostconditionsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history) →
      InvariantsAtReturn _ info (returnFrame _ params result a1.store a2.store a2.history) →
      SiteEdge row id (callContinuation _ (siteActs st before) info) after a2 b
        (FromCall (siteActs st before) info a1 a2 result.held args) out →
      SiteRun c derive row alive id q b out loops
  | enter (p q acts info st a b prior out loops) : q ∈ c.order → SymCode.into c q = .header p acts info →
      siteAt c derive p = some st → SiteRun c derive row alive id p a prior loops →
      SiteEdge row id st acts a b prior out →
      HeaderFormed derive (siteActs st acts) info (nextStates c derive q) →
      BinderHolds _ info (siteActs st acts) b false →
      ReadsHeld _ (siteActs st acts) b ((siteActs st acts).valueReads info.endpoints) →
      VisitReads row alive derive (siteActs st acts) (siteActs st acts) (baseBatchState (siteActs st acts) info) info
        (nextStates c derive q) b out ((baseBatchState (siteActs st acts) info).readsFor info.stated) →
      SiteRun c derive row alive id q b (FromHeader (siteActs st acts) (siteActs st acts) info b out)
        (⟨q, siteActs st acts, info, b, FromHeader (siteActs st acts) (siteActs st acts) info b out⟩ :: loops)
  | next (p acts st a b prior out loop loops) : (p, acts) ∈ SymCode.nextInputs c loop.point →
      siteAt c derive p = some st → SiteRun c derive row alive id p a prior (loop :: loops) →
      SiteEdge row id st acts a b prior out →
      UnwrittenKept _ loop.enter loop.info loop.at_ b → BinderHolds _ loop.info loop.enter b true →
      NextBinder loop.enter loop.info loop.at_ b → TookKept loop.enter loop.at_ b →
      VisitReads row alive derive loop.enter (siteActs st acts) (nextBatchState (siteActs st acts) loop.info) loop.info
        (nextStates c derive loop.point) b out
        ((nextBatchState (siteActs st acts) loop.info).readsFor loop.info.stated ++
          (nextBatchState (siteActs st acts) loop.info).valueReads loop.info.endpoints) →
      SiteRun c derive row alive id loop.point b (FromHeader loop.enter (siteActs st acts) loop.info b out)
        ({ loop with at_ := b, last := FromHeader loop.enter (siteActs st acts) loop.info b out } :: loops)
  | leave (p a prior loop loops) : SiteRun c derive row alive id p a prior (loop :: loops) →
      SiteRun c derive row alive id p a prior loops
  | others (p a b prior loops) : SiteRun c derive row alive id p a prior loops → b.entry = a.entry →
      b.place = a.place → b.took = a.took →
      (∀ st, siteAt c derive p = some st → ∀ v, prior v → CoversUnder _ st a v → Untouched _ st v a b) →
      SiteRun c derive row alive id p b prior loops

/-! ## The loops a run is in -/

variable {c : SrcCode (siteStateSetting src)} {derive : SiteState src → Obligation → Bool}
  {row : List RowEntry} {alive : String → Prop} {id : ActId}

/-- The last visit of each loop the run is in, each seen from the state on
entering the loop inside it. -/
def Visited (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (row : List RowEntry) (alive : String → Prop) : List (OpenLoop src) → SiteState src → SValuation → Prop
  | [], _, _ => True
  | loop :: loops, s, v => ∃ u first initial,
      MeasuredHeader derive loop.enter loop.info (nextStates c derive loop.point) loop.at_ loop.last u ∧
      ReferentVersions.HeaderStart row alive loop.enter u first initial ∧ RowsTyped loop.enter u ∧
      WF loop.enter ∧ HeaderFormed derive loop.enter loop.info (nextStates c derive loop.point) ∧
      siteAt c derive loop.point = some (header _ derive loop.enter loop.info).readMeasures ∧
      (∀ n ∈ loop.enter.nodes, n ∈ s.nodes) ∧ KeepsInputs loop.enter u v ∧
      Visited c derive row alive loops loop.enter u

/-- A transfer that keeps the values of its input keeps the visits. -/
theorem Visited.onward {loops : List (OpenLoop src)} {s t : SiteState src} {v w : SValuation}
    (h : Visited c derive row alive loops s v) (ws : s.WellFormed = true) (sub : ∀ n ∈ s.nodes, n ∈ t.nodes)
    (keeps : KeepsInputs s v w) : Visited c derive row alive loops t w := by
  cases loops with
  | nil => trivial
  | cons loop loops =>
    obtain ⟨u, first, initial, seen, start, typed, wf, formed, look, inside, kept, rest⟩ := h
    exact ⟨u, first, initial, seen, start, typed, wf, formed, look, fun n hn => sub n (inside n hn),
      Identities.keeps_trans kept (Identities.keeps_down wf.wellFormed ws inside keeps), rest⟩

/-! ## The state a transfer gives -/

theorem made_at (ordered : SymCode.Ordered c) {q : SPt} (mem : q ∈ c.order)
    {into : Into (siteStateSetting src) SPt} (edge : SymCode.into c q = into) {raw : SiteState src}
    (made : siteTransferRule derive (fun d => siteAt c derive d) into = some raw) :
    siteAt c derive q = some raw.readMeasures := by
  refine (SoloTable.at_point c derive ordered mem).trans ?_
  rw [edge]
  unfold siteTransfer
  rw [made]
  rfl

private theorem joined_rule {j : String} {fork : SPt} {inputs : List (SPt × List (Act (siteStateSetting src)))}
    {fs : SiteState src} {sts : List (SiteState src)} (hf : siteAt c derive fork = some fs)
    (hs : edgeStates c derive inputs = some sts) :
    siteTransferRule derive (fun d => siteAt c derive d) (.join j fork inputs) = some (join _ j fs sts) := by
  change ((siteAt c derive fork).bind fun f => (edgeStates c derive inputs).bind fun xs =>
    some (join _ j f xs)) = _
  rw [hf, hs]
  rfl

private theorem next_state {q p : SPt} {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    (mem : (p, acts) ∈ SymCode.nextInputs c q) (at_ : siteAt c derive p = some st) :
    siteActs st acts ∈ nextStates c derive q := by
  refine List.mem_filterMap.mpr ⟨(p, acts), mem, ?_⟩
  change (siteAt c derive p).map (fun st => siteActs st acts) = _
  rw [at_]
  rfl

/-! ## Coverage along the run -/

/-- One visit of a header, from the evidence of its input. -/
private theorem visit (rules : SiteRules src) (sound : DerivesSound (siteStateSetting src) derive)
    {enter input batch : SiteState src} {info : HeaderInfo} {q : SPt} {b first : ArrivalAt (siteStateSetting src)}
    {out : SValuation → Prop} {v initial : SValuation} {reads : List Term}
    (wf : WF enter) (formed : HeaderFormed derive enter info (nextStates c derive q))
    (here : SitePoint row alive input b out v) (typed : RowsTyped enter v)
    (asked : VisitReads row alive derive enter input batch info (nextStates c derive q) b out reads)
    (hist : LoopInput enter info (nextStates c derive q) input b v)
    (start : ReferentVersions.HeaderStart row alive enter v first initial)
    (look : siteAt c derive q = some (header _ derive enter info).readMeasures)
    {loops : List (OpenLoop src)} (rest : Visited c derive row alive loops enter v) :
    ∃ z, SitePoint row alive (header _ derive enter info).readMeasures b (FromHeader enter input info b out) z ∧
      Visited c derive row alive (⟨q, enter, info, b, FromHeader enter input info b out⟩ :: loops)
        (header _ derive enter info).readMeasures z := by
  obtain ⟨z, seen, saved, keeps, values⟩ := hist.withValues rules.laws sound wf formed.every formed.formed
    formed.apart formed.accepted here.measured.input asked.available formed.kept start here.values
    (asked.cuts v here.measured.input here.measured.covered) asked.tracked
  have nodes := (headerExtends _ derive rules.laws enter info _ wf.wellFormed formed.formed).2.2.2.2.1.1.1
  have same : z.took = v.took := seen.raw.covered.1.trans here.measured.covered.1.symm
  have before := typed.took same
  have point : SitePoint row alive (header _ derive enter info) b (FromHeader enter input info b out) z :=
    ⟨seen.raw, before.of_rows (RowsFrom.header derive enter info) seen.raw.wf.wellFormed nodes, values⟩
  have more := readMeasures_more rules.laws seen.raw.wf
  exact ⟨z, point.close rules, z, first, initial, seen, saved, before, wf, formed, look,
    fun n hn => more.quiet.adds.nodes n (nodes n hn), fun _ _ => rfl,
    rest.onward wf.wellFormed (fun _ hn => hn) keeps⟩

/-- Every arrival of a run is covered by the state the table has at its
point, under a valuation carried from the entry. Its premises are those of
the run's own edges, the laws of the setting, and that the derivation the
code uses is sound. -/
theorem run_covered (rules : SiteRules src) (ordered : SymCode.Ordered c)
    (sound : DerivesSound (siteStateSetting src) derive) {p : SPt} {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : SiteRun c derive row alive id p a prior loops) :
    ∃ s v, siteAt c derive p = some s ∧ SitePoint row alive s a prior v ∧ Visited c derive row alive loops s v := by
  induction run with
  | entry q sig a listed edge arr =>
    obtain ⟨v, point⟩ := SitePoint.entry (row := row) (alive := alive) rules arr
    exact ⟨_, v, made_at ordered listed edge rfl, point, trivial⟩
  | step p q acts st a b prior out loops listed edge look _ taken ih =>
    obtain ⟨s, v, here, point, open_⟩ := ih
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    have more := readMeasures_more rules.laws next.measured.wf
    refine ⟨_, w, made_at ordered listed edge (raw := siteActs st acts) ?_, next.close rules,
      (open_.onward point.measured.wf.wellFormed sub keeps).onward next.measured.wf.wellFormed
        more.quiet.adds.nodes fun _ _ => rfl⟩
    change (siteAt c derive p).map (fun st => siteActs st acts) = _
    rw [look]
    rfl
  | join q j fork fs inputs sts i p acts st a b prior out loops listed edge atFork states formed wfs rooted selected
      look fresh _ taken ih =>
    obtain ⟨s, v, here, point, open_⟩ := ih
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts states i _ selected
    change (siteAt c derive p).map (fun st => siteActs st acts) = some t at eq
    rw [look, Option.map_some, Option.some.injEq] at eq
    subst t
    obtain ⟨done, more, into⟩ := next.join rules formed wfs rooted place fresh
    exact ⟨_, _, made_at ordered listed edge (joined_rule atFork states), done,
      (open_.onward point.measured.wf.wellFormed sub keeps).onward next.measured.wf.wellFormed into more⟩
  | invariant p q acts inv site st a b prior out loops listed edge look _ taken apart available held tracked ih =>
    obtain ⟨s, v, here, point, open_⟩ := ih
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    obtain ⟨z, done, kept, into⟩ := next.invariant rules sound site apart available held tracked
    have more := readMeasures_more rules.laws done.measured.wf
    refine ⟨_, z, made_at ordered listed edge (raw := State.localInvariant derive (siteActs st acts) inv site) ?_,
      done.close rules, ((open_.onward point.measured.wf.wellFormed sub keeps).onward next.measured.wf.wellFormed
        into kept).onward done.measured.wf.wellFormed more.quiet.adds.nodes fun _ _ => rfl⟩
    change ((siteAt c derive p).map (fun st => siteActs st acts)).map _ = _
    rw [look]
    rfl
  | returned p q before info after st a a1 a2 b prior args out params result loops listed edge look _ taken formed
      back res posts invs finish ih =>
    obtain ⟨s, v, here, point, open_⟩ := ih
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨u, called, keeps, sub⟩ := point.acts rules taken
    obtain ⟨done, passed, cuts⟩ := back u called.measured.input called.measured.covered
    obtain ⟨z, resumed, kept, into⟩ := called.returned rules formed done passed res posts invs cuts
    obtain ⟨w, next, last, inside⟩ := resumed.acts rules finish
    have more := readMeasures_more rules.laws next.measured.wf
    refine ⟨_, w, made_at ordered listed edge
        (raw := siteActs (callContinuation _ (siteActs st before) info) after) ?_, next.close rules,
      (((open_.onward point.measured.wf.wellFormed sub keeps).onward called.measured.wf.wellFormed into kept).onward
        resumed.measured.wf.wellFormed inside last).onward next.measured.wf.wellFormed
          more.quiet.adds.nodes fun _ _ => rfl⟩
    change ((siteAt c derive p).map (fun st => siteActs st before)).map _ = _
    rw [look]
    rfl
  | enter p q acts info st a b prior out loops listed edge look _ taken formed binder ends asked ih =>
    obtain ⟨s, v, here, point, open_⟩ := ih
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    obtain ⟨hist, start⟩ := LoopInput.first (nexts := nextStates c derive q) next.measured next.values binder
      asked.summary ends asked.held asked.sources
    have found : siteAt c derive q = some (header _ derive (siteActs st acts) info).readMeasures := by
      refine made_at ordered listed edge ?_
      change ((siteAt c derive p).map (fun st => siteActs st acts)).map _ = _
      rw [look]
      rfl
    obtain ⟨z, done, visited⟩ := visit rules sound next.measured.wf formed next next.typed asked hist start found
      (open_.onward point.measured.wf.wellFormed sub keeps)
    exact ⟨_, z, found, done, visited⟩
  | next p acts st a b prior out loop loops mem look _ taken unchanged binder counts took asked ih =>
    obtain ⟨s, v, here, point, open_⟩ := ih
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨w, next, keeps, sub⟩ := point.acts rules taken
    obtain ⟨u, first, initial, seen, start, typed, wf, formed, found, inside, kept, rest⟩ := open_
    have since : KeepsInputs loop.enter u w := Identities.keeps_trans kept
      (Identities.keeps_down wf.wellFormed point.measured.wf.wellFormed inside keeps)
    obtain ⟨hist, begun⟩ := seen.next start wf next.measured (next_state mem look) unchanged binder counts took
      asked.summary since asked.held asked.sources
    obtain ⟨z, done, visited⟩ := visit rules sound wf formed next
      (typed.kept took seen.raw.covered.1 next.measured.covered.1) asked hist begun found
      (rest.onward wf.wellFormed (fun _ hn => hn) since)
    exact ⟨_, z, found, done, visited⟩
  | leave p a prior loop loops _ ih =>
    obtain ⟨s, v, here, point, u, _, _, _, _, _, wf, _, _, inside, kept, rest⟩ := ih
    exact ⟨s, v, here, point, rest.onward wf.wellFormed inside kept⟩
  | others p a b prior loops _ start place took away ih =>
    obtain ⟨s, v, here, point, open_⟩ := ih
    exact ⟨s, v, here,
      point.others rules start place took (away s here v point.measured.input point.measured.covered), open_⟩

end Kernel.SiteSteps
