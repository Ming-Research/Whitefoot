module

public import Whitefoot.ReadProgram.AcceptedNames
public import Whitefoot.ReadProgram.ParallelLaws
public import Whitefoot.ReadProgram.ReaderLinks
public import Whitefoot.ReadProgram.ViewBounds
public import Whitefoot.ReadProgram.CellLaws
public import Whitefoot.ReadRecords.ProgramProof
public import Whitefoot.ChapterSettingProof.OwnTypes
public import Whitefoot.SafetyProof.StatementHistory
public import Whitefoot.CallProof.WrapperReads
public import Whitefoot.CallProof.ReturnBindings
public import Whitefoot.CallProof.HandBackPrivate
public import Whitefoot.CallProof.HandBackListing
public import Whitefoot.OwnProofs.ReadsTyped
public import Whitefoot.ConcurrencyProof.StrandSteps
public import Whitefoot.ConcurrencyProof.EntryRoutes
public import Whitefoot.SafetyProof.PrefixFrames
public import Whitefoot.CodeProgress
public import Whitefoot.CallProof.Progress
public import Whitefoot.SafetyProof.Calls
public import Whitefoot.StateCallLengths
public import Whitefoot.ViewsProof.Arguments
public import Whitefoot.ViewsProof.Typed

/-! # Conditional construction of the safety statements

Each input chooses one reading. Only the downstream chapter consumers
see a proof of race freedom over all executions. -/

@[expose] public section


namespace Kernel.SafetyAssembly
open PrefixInduction ReadyArrivalsProof
open Kernel.PrefixInduction.StatementHistory

/-- No struct of a read program declares a variant [GRAM-4]: its own are read
from their records, and a list of results is a struct of fields alone. -/
theorem concretePlain (g : ReadProgram.Given) (src : SourceProgram) (prm : RowParams) :
    let b := ReadProgram.builtOf g src
    (ReadProgram.chapterInput b (ReadProgram.outerOf b) prm).StructsPlain := by
  intro b id d found kind
  change (((Inventory.ofProgram g.modules g.types (ReadRecords.readProgram src)).decls ++
    ReadProgram.listDecls b.parts b.listLengths).find? (·.1 == id)).map (·.2) = some d at found
  rw [List.find?_append] at found
  cases own : (Inventory.ofProgram g.modules g.types (ReadRecords.readProgram src)).decls.find?
      (·.1 == id) with
  | some e =>
    rw [own] at found
    refine ChapterInput.structsPlain_ofProgram (pr := g.modules) (l3 := g.types)
      (ReadRecords.readProgram_format src) id d ?_ kind
    unfold Inventory.find?
    rw [own]
    exact found
  | none =>
    rw [own, Option.none_or] at found
    obtain ⟨e, listed, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨c, _, made⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some listed)
    split at made <;> cases made
    rfl

theorem concreteLawful (g : ReadProgram.Given) (src : SourceProgram) (prm : RowParams) :
    let b := ReadProgram.builtOf g src
    let I := ReadProgram.chapterInput b (ReadProgram.outerOf b) prm
    (∀ id d, I.inv.find? id = some d → (d.variants.map (·.name)).Nodup) →
    (∀ id d, I.inv.find? id = some d →
      (d.fields.map (·.name)).Nodup ∧ ∀ v ∈ d.variants, (v.fields.map (·.name)).Nodup) →
    I.Lawful := by
  exact ReadProgram.programLawful g src prm (concretePlain g src prm)

theorem readerLawful {g : ReadProgram.Given} {src : SourceProgram} {std : Modules.DirId}
    (ok : (ReadProgram.reader g std).Accepts src) : (ReadProgram.project g src).input.Lawful := by
  have names := ReadProgram.acceptedNames ok
  obtain ⟨built,outer,_⟩ := ReadProgram.parallelSource (ReadProgram.projected ok).1
  unfold ReadProgram.Parallel.input at names ⊢
  rw [outer,built] at names ⊢
  exact concreteLawful g src _ names.variantNames names.fieldNames

theorem readerStateLaws {g : ReadProgram.Given} {src : SourceProgram} {std : Modules.DirId}
    (ok : (ReadProgram.reader g std).Accepts src) : StateLaws ((ReadProgram.reader g std).setting src) :=
  ChapterInput.stateLaws (readerLawful ok)

#print axioms readerLawful
#print axioms readerStateLaws

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {u v : Machine P} {src : StepSource}

private theorem initialStrand {st : Strand P} (mem : st ∈ (Machine.start c).strands) :
    st.steps = 0 ∧ st.mode = .run := by
  simp only [Machine.start, Machine.startAt, List.mem_singleton] at mem
  subst st
  exact ⟨rfl, rfl⟩

private theorem noReturn (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) (rest : Reaches c env v (Machine.start c)) : False := by
  have first := StrandSteps.taken_le (.refl _) reach
  have next := StrandSteps.taken_lt reach step
  have last := StrandSteps.taken_le (reach.tail step) rest
  omega

theorem rowsAtStart (c : C) (env : Env) : RowsStayLocalIn c env (Machine.start c : Machine P) := by
  have never {m : Machine P} {s : StrandId} (taken : StepTaken c env (Machine.start c) m s) : False := by
    obtain ⟨reach, _, step, rest⟩ := taken
    exact noReturn (src := .strand s) reach step rest
  refine ⟨fun _ _ _ _ _ _ _ taken => (never taken).elim,
    fun _ _ st _ _ _ _ reach step rest => (noReturn (src := .host st.id) reach step rest).elim,
    fun _ _ _ _ _ _ _ _ _ taken => (never taken).elim, ?_⟩
  intro m st _ _ _ _ _ _ _ _ pass mem mode
  obtain ⟨reach, back⟩ := pass
  cases back with
  | refl => rw [(initialStrand mem).2] at mode; contradiction
  | step _ _ _ _ first rest => exact (noReturn reach first rest).elim

#print axioms rowsAtStart
end

namespace Input
variable {R : Reader} (i : Input R) (d : Reading R)

/-- The entry body used by the ordered locality proof has the caller's
frozen routes from the original entry conditions. -/
theorem entryRoutes {b : Body R.BodyTy} (body : (i.real d).prog[0]? = some b) :
    FrozenBorrow.EntryRoutes b (Code.entryStart (P := SourcePt) (i.real d).code) :=
  FrozenBorrow.entryRoutes_of_kept (i.base.entry.2.kept b body)

#print axioms entryRoutes

/-- Where the reading marks a running frame's point as a member's end, the
code ends a member of the same function there. The reading chooses its marks
freely and `MembersRealized` fixes only the shape of the row at one. Only
this direction is asked. -/
def EndsAreCodeEnds : Prop :=
  ∀ m s st f name, RunningFrame i.code i.env m s st f →
    d.memberEnd f.point = some name → i.code.code.memberEnd f.point = some name

/-- The selected function and its first ownership body, read at the
same node. The reading uses the ordinary invocation of that function. -/
def ProcessReading : Prop :=
  ∃ b inputs, (R.bodies i.src)[0]? = some b ∧ 0 < b.nodes.length ∧
    EntryBindings.processParams inputs b.params ∧
    (∀ sig, R.entrySig i.src = some sig → EntryBindings.sameModes sig.params b.params) ∧
    d.nodes (Code.entry i.code) = some (0, 0)

structure Static : Prop where
  views : letI := R.bodyTypes i.src;
          ViewPremises (R.cells i.src) (R.answers i.src) (R.bodies i.src) (R.functions i.src)
            (R.nodeStates i.src) d.views
  nodes : CallNodesRealized i.code (R.functions i.src) (i.calls d)
  structural : ControlCellsStructural i.code (R.functions i.src) (i.calls d)
  members : MembersRealized i.code (R.functions i.src) (i.calls d)
  ends : i.EndsAreCodeEnds d
  cells : letI := R.bodyTypes i.src;
          CellsMatchTypes (R.cells i.src) d.variant d.okTag d.errTag
  paths : letI := R.bodyTypes i.src;
          PathsResolveByStep (R.functions i.src) (i.calls d)
  lawful : ∀ fn j, LawfulCells (R.nodeStates i.src fn j).tc
  written : letI := R.bodyTypes i.src;
            ∀ f ∈ R.functions i.src, f.boundary.NamesNoSummary
  process : i.ProcessReading d
  opens : letI := R.bodyTypes i.src;
          OpensOnlyWhereWaiting (R.functions i.src) (i.calls d)
  unkeyed : letI := R.bodyTypes i.src;
            CoversUnkeyed (R.functions i.src) (i.calls d)
  runs : RunsAgree d.views d.nodes (i.calls d) d.ownVal
  listed : ∀ pt k j, d.nodes pt = some (k, j) → k < (R.bodies i.src).length
  places : RowsNameTheirPlaces (P := SourcePt) i.code i.env
  tellsWaits : ViewsTellWaits (R.code i.src) (R.views i.src)
  callsWait : CallsDeclareWaits (R.code i.src).base.params (R.code i.src).base.source = true
  creations : WordOrigins.WordInputs i.code i.env (R.judges i.src) (R.views i.src) (R.cells i.src)
  permitted : SitesPermitted (R.code i.src)
  sites : SitesFormed (R.code i.src)
  whole : CallProof.NamesWhole (R.code i.src) (i.calls d)
  membersAt : ViewsHaveTheirMembers (R.code i.src) (R.judges i.src) (R.views i.src)
  launchCells : CellsStandForThemselves i.code i.env (R.views i.src) (launchDenotes (i.view d))
  names : ReaderNames (R.code i.src).base.params (R.code i.src).base.source
  grounds : Grounds i.code i.env (R.judges i.src) (i.view d)

variable {i d}

/-- The actual first point is inhabited. In particular the implication
in EntryCallMade applies after following any leading control vertices. -/
theorem Static.processNode (s : i.Static d) :
    ∃ (f : Fn R.BodyTy R.Clause) (view : BodyView R.BodyTy),
      AtNode (R.functions i.src) (i.calls d) (Code.entry i.code : SourcePt)
      (d.views.name 0) (d.views.node 0 0) f view ∧
      firstExecution view view.vertices view.entry = some (d.views.node 0 0) ∧
      d.views.node 0 0 < view.nodes.length := by
  letI := R.bodyTypes i.src
  obtain ⟨b, _, first, positive, _, _, entry⟩ := s.process
  have clauses := ViewsProof.clauses s.views.agree.program
  obtain ⟨f, view, fn, body, bound⟩ := ViewsProof.view_exists clauses.functions clauses.numbered
    first (List.getElem?_eq_getElem positive)
  have numbered := ViewsProof.functionsAll_at clauses.numbered first fn
  try dsimp only at numbered
  rw [body] at numbered
  exact ⟨f, view, ⟨s.runs.site _ _ _ entry, fn, body⟩,
    beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp numbered).1).2, bound⟩

#print axioms Static.processNode

theorem Static.made (s : i.Static d) :
    letI := R.bodyTypes i.src
    EntryCallMade i.code (R.functions i.src) (i.calls d) (i.invocationCall d) := by
  letI := R.bodyTypes i.src
  obtain ⟨b, inputs, first, _, shape, modes, _⟩ := s.process
  obtain ⟨f, view, node, _, _⟩ := s.processNode
  have sig := ViewsProof.functionsAll_at (ViewsProof.clauses s.views.agree.program).signatures
    first node.fn
  try dsimp only at sig
  have params : b.params = f.boundary.bodyParams :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sig).1).2
  have owned : ∀ p ∈ f.boundary.params, p.mode = .owned := by
    intro p member
    have listed : (p.name, p.type, if p.mode == .owned then BindMode.own else .ref) ∈ b.params := by
      rw [params]
      exact List.mem_map.mpr ⟨p, member, rfl⟩
    rcases shape with empty | ⟨x, one⟩
    · simp [empty] at listed
    · cases mode : p.mode <;> simp [one, mode] at listed ⊢
  have checked := (ViewsProof.accepted_function i.accepts.calls
    (ViewsProof.fn_name node.fn).1 node.body).2.1
  have row : f.boundary.row = [] := by
    cases eq : f.boundary.row with
    | nil => rfl
    | cons e es =>
      have mem : e ∈ f.boundary.row := by simp [eq]
      obtain ⟨p, hp, _⟩ := List.mem_map.mp (eff1Check_entry checked mem).1
      obtain ⟨inside, ref⟩ := List.mem_filter.mp hp
      simp [owned p inside] at ref
  obtain ⟨decl, named, received, _⟩ := i.base.entry.1
  obtain ⟨ct, ot, typed, _⟩ := i.base.entry.2.typed
  rw [first] at typed
  rw [i.invocationCall_eq d node.fn]
  apply CallProof.process_made node owned row
  intro x h mem
  exact (EntryBindings.process_support shape (modes decl named) received typed mem).1

/-- The invocation at the selected node, with the very first frame's
valuation and store. This also witnesses that the universal entry
obligation in the call induction has an instance. -/
theorem Static.invocation (s : i.Static d) :
    letI := R.bodyTypes i.src
    ∃ (f : Fn R.BodyTy R.Clause) (view : BodyView R.BodyTy),
      AtNode (R.functions i.src) (i.calls d) (Code.entry i.code : SourcePt)
        (d.views.name 0) (d.views.node 0 0) f view ∧ d.views.node 0 0 < view.nodes.length ∧
      (i.invocationCall d).Made f.boundary ((i.calls d).states (d.views.name 0) (d.views.node 0 0))
        ((i.calls d).val (Machine.start i.code) (startFrame i.code))
        (Machine.start i.code : Machine SourcePt).store (startFrame (P := SourcePt) i.code).act := by
  letI := R.bodyTypes i.src
  obtain ⟨f, view, node, _, bound⟩ := s.processNode
  exact ⟨f, view, node, bound, s.made _ f view node⟩

#print axioms Static.invocation

/-- The same declarations type the original arguments, caller and objects
and seed the execution's creation history. Only the invocation uses the
value restriction. Later creation sites still need their checked types. -/
theorem Static.initialCreations (s : i.Static d) (initial : i.Initial d)
    {table : TypeTable} {number : R.BodyTy → Nat} {valid : R.BodyTy → Prop} {decision : R.BodyTy}
    (flag : ∀ e u, (R.cells i.src).object e = some u → (R.cells i.src).handle e = true)
    (agree : HandleTypeAgreement (R.cells i.src) table number valid decision)
    (last : Event)
    (rows : ActualCreationFacts i.code i.env last (R.cells i.src) d.nodes (R.bodies i.src)
      (HandleTypes.Trail (i.real d).run) table number valid) :
    let H := i.start.creations d.nodes.object
    HandleTypes.Trail (i.real d).run (Machine.start i.code) H ∧
    CreationTypesAt (Machine.start i.code : Event) H ∧
    FrozenHoldsNoShared (Machine.start i.code : Event) ∧ CreationsListHandles i.code i.env last := by
  obtain ⟨b, _, first, _, _, modes, _⟩ := s.process
  exact initial.initialCreations first modes i.base.frozen flag agree last rows

theorem Static.basis (s : i.Static d) : i.Basis d := by
  letI := R.bodyTypes i.src
  exact prefixCallBasis d.witness i.base i.accepts (i.invocationCall d) s.nodes s.structural s.members
    s.views.agree s.views.constArgs s.paths s.lawful s.written s.made s.opens s.unkeyed s.runs s.listed

theorem Static.siteInputs (s : i.Static d)
    (texts : ReaderTexts (R.code i.src).base.params (R.code i.src).base.source) :
    SiteInputs i.code i.env (R.judges i.src) (i.view d) := by
  obtain ⟨_, _, typed, _⟩ := i.base.entry.2.typed
  have rows := siteCode_membersWaitAsTold (c := i.code) (env := i.env) (ty := R.typing i.src)
    ⟨i.accepts.contexts, s.sites, texts, s.permitted.membersStayInRegion, s.callsWait⟩ s.tellsWaits
  exact ⟨permittedLaunches_started i.base.choice, s.sites, s.membersAt, s.launchCells,
    fun u m src reach free step counted =>
      ⟨rows u m src reach free step, s.creations.atEdge reach free step (s.places u m src reach free step)
        (fun a b t on => counted a b t on.before on.step on.after) (rows u m src reach free step)⟩,
    s.places, s.names, typed.callerPlain⟩

/-- The same premise at one turn of an execution, on the realization that
the handback evidence reads. -/
theorem Static.endsAt (s : i.Static d) (ms : Nat → Event) (t : Nat) :
    ∀ u st fr name, RunningFrame i.code i.env (ms t) u st fr →
      (i.calls d).memberEnd fr.point = some name → i.code.code.memberEnd fr.point = some name :=
  fun u st fr name run marked => s.ends (ms t) u st fr name run marked

/-- The rows on the way to a turn name their own places, once no machine
before it has a race. -/
theorem Static.stays (s : i.Static d)
    (free : ∀ m, Reaches i.code i.env (Machine.start i.code) m → ¬ Race m.trace)
    {ms : Nat → Event} {p : Nat} (run : RunTo i.code i.env ms p) (pos : 0 < p) :
    RowsStayLocalIn i.code i.env (ms p) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  obtain ⟨src, step⟩ := run.2 q (Nat.lt_succ_self q)
  have reach := run.started (Nat.le_succ q)
  exact s.places _ _ src reach (free _ reach) step

/-- Keep the exact prior list for source arrivals. The incoming race
evidence also excludes a member wait before any next turn is chosen. -/
theorem atHistory (i : Input R) (d : Reading R) (basis : i.Basis d) (h : i.Local d i.sourceStore)
    (sites : OrderedSites i.code i.env (R.judges i.src) (i.view d) (i.Done d i.sourceStore))
    {m xs} (ex : Execution i.code i.env (m :: xs)) (none : NoneTaken m) :
    i.Done d i.sourceStore m xs ∧ Finished i.code i.env (R.judges i.src) (i.view d) m ∧ ∀ s, ¬ MemberWaits i.code m s :=
  orderedHistoryWithWaits sites (h.rules basis sites.formed) ex none

/-- Prefix API for the same witness and started code, without a premise
about later launches or the rest of the execution. -/
theorem atMachine (basis : i.Basis d) (h : i.Local d i.sourceStore)
    (sites : OrderedSites i.code i.env (R.judges i.src) (i.view d) (i.Done d i.sourceStore))
    (m : Machine SourcePt) (reach : Reaches i.code i.env (Machine.start i.code) m) (none : NoneTaken m) :
    Histories i.code i.env (i.Done d i.sourceStore) m ∧ HandlesCountedIn m ∧ ¬ Race m.trace ∧ HandlesInOrder m := by
  obtain ⟨hist, now⟩ := h.reached basis sites m reach none
  exact ⟨hist, now.count, now.order⟩

variable (i d)

/-- The rest of realization. The running rows come from the history. -/
structure Formation : Prop where
  activation : ∀ a, PointReading.act (Code.entry (P := SourcePt) i.code) a = a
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
  keys : RaceFreeRuns i.code i.env →
    KeysFollowTheirNode i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src)
      d.nodes d.types d.ownVal d.keyOrigins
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
  types : RaceFreeRuns i.code i.env → RowsKeepHandleTypes (i.real d)
  literals : literalsWithoutHandles (R.bodies i.src) = true

/-- Each access evidence producer receives the same trace cut. -/
def AtCut (P : (Nat → Event) → Nat → Prop) : Prop :=
  ∀ ms p, RunTo i.code i.env ms p →
    CallProof.MemberEndpoint i.code i.env (R.judges i.src) (i.view d) (ms p) →
    ∀ before last, CallProof.TraceCut (ms p) before last → P ms p

def AtMemberCut (P : (Nat → Event) → Nat → Prop) : Prop :=
  i.AtCut d fun ms p => MemberPrefixesMatch →
    MemberPast i.code i.env (R.judges i.src) (i.view d) (ms p) → P ms p

/-- Negative control for unrenamed member reads. -/
abbrev rawStore (m : Event) := m.store

structure Members : Prop where
  cells : CallProof.CellsAtLaunch i.code i.env (i.view d)
  row : letI := R.bodyTypes i.src;
        i.AtCut d (CallProof.RowInputsAt (R.functions i.src) i.code (i.calls d) i.env)
  reads : letI := R.bodyTypes i.src;
    i.AtCut d (CallProof.WrapperReads (R.functions i.src) i.code i.env (i.calls d))
  states : i.AtCut d fun ms p => ∀ q, q ≤ p → PassedStatesHeldAt i.code i.env (i.calls d) ms q
  mixed : letI := R.bodyTypes i.src;
          i.AtCut d (CallProof.MixedReads (R.functions i.src) i.code i.env (i.calls d) (R.judges i.src) (i.view d) (i.invocationCall d))
  other : letI := R.bodyTypes i.src;
          i.AtMemberCut d (CallProof.LayerStep false (R.functions i.src) i.code i.env (i.calls d) (i.view d))
  calls : letI := R.bodyTypes i.src;
          i.AtMemberCut d (CallProof.CallLocal (R.functions i.src) i.code i.env (i.calls d) (i.view d))
  copies : letI := R.bodyTypes i.src;
    ∀ call, i.AtMemberCut d (CallProof.CopyLocal call (R.functions i.src) i.code i.env (i.calls d) (i.view d))
  reserved : i.AtCut d (CallProof.ReservedCells i.code i.env)
  joint : i.AtCut d fun ms p => ∀ j st g xs cs next y k,
    CallProof.MemberLaunch i.code i.env ms p j st g xs cs next y k →
    ¬ Race (ms j).trace → Physical.PlainJoint (launchDenotes (i.view d) (ms j) g) k.index
  reduces : ReductionsAreDefined (P := SourcePt) i.code i.env
  /-- The layers of the routes read by the cells of the launches, where a
  machine before the step's end took permission. -/
  layered : ∀ m n src, Reaches i.code i.env (Machine.start i.code) m → ¬ Race m.trace →
    stepAt i.code i.env m src = some n → ¬ Before i.code i.env NoneTaken n →
    ∀ D, ReadAtLaunches i.code i.env (CallProof.physical i.code (R.views i.src) (launchDenotes (i.view d))) n D →
      RowsKeptBy (FrozenBorrow.Order.Supported i.code i.env (viewsAt i.code (R.views i.src) n) D n) i.code i.env n
  taken : ∃ D : CellDomain,
    TakenRules i.code i.env (R.judges i.src) (i.view d) (i.Done d i.sourceStore)
      (Earlier i.code i.env (R.judges i.src) (i.view d) D) ∧
    ∀ u m src, Reaches i.code i.env (Machine.start i.code) u → stepAt i.code i.env u src = some m →
      Before i.code i.env (Finished i.code i.env (R.judges i.src) (i.view d)) m →
      Before i.code i.env (Earlier i.code i.env (R.judges i.src) (i.view d) D) m →
      Finished i.code i.env (R.judges i.src) (i.view d) m → PrefixRoom.Cut i.env m →
      Supplement i.code i.env (R.judges i.src) (i.view d) D m

/-- The checked source row belongs to the very pair used for progress.
At an empty return the two views must agree on the end marker. -/
def Boundary (m : Event) (st : Strand SourcePt) (f : Frame SourcePt) (u : Row SourcePt) : Prop :=
  ∀ rest, st.frames = f :: rest →
    (∃ k j, d.nodes f.point = some (k, j) ∧
      frameRealizes (R.cells i.src) (d.ownVal m f) (R.bodies i.src) d.nodes (R.answers i.src) k j
        (i.sourceStore m) (u.storeBefore st.reach f.point (i.sourceStore m)) f rest (m.counts f.origin).started
        (execRow st.reach u (i.sourceStore m) []) = true) ∨
    ∃ below tail name, rest = below :: tail ∧
      OrderedReturn (R.bodies i.src) d.nodes i.code m st f below ∧
      d.memberEnd f.point = some name

/-- Per-step inputs for #2370 and #2327. The selected pair is for the
current frame, including the first frame resumed after a hand-back. -/
structure OrderedInputs : Prop where
  access : ∀ ms n, RunTo i.code i.env ms n → NoneTaken (ms n) →
    i.Done d i.sourceStore (ms n) (prior ms n) →
    ∀ s st f, RunningFrame i.code i.env (ms n) s st f →
      MemberOwnership.Homes (ms n) f ∧
      ∃ ok D C u, MemberOwnership.Rows i.code (ms n) st f ok D C u ∧
        i.Boundary d (ms n) st f u ∧
        (∀ why ctl, D why ctl → stuckOwner why ≠ some .ownership) ∧
        ∀ row now es, RowPrefix st.reach u (i.sourceStore (ms n)) row now es →
          MemberOwnership.Available st.reach now row
  header : ∀ ms n, RunTo i.code i.env ms n → NoneTaken (ms n) →
    i.Done d i.sourceStore (ms n) (prior ms n) → OrderedHeader d.witness i.src (ms n)
  other : ∀ ms n, RunTo i.code i.env ms n → NoneTaken (ms n) →
    i.Done d i.sourceStore (ms n) (prior ms n) → OtherOwnershipSites i.code i.env (ms n)

theorem OrderedInputs.checks {i : Input R} {d : Reading R} (inputs : i.OrderedInputs d)
    {ms n} (run : RunTo i.code i.env ms n) (limit : NoneTaken (ms n))
    (done : i.Done d i.sourceStore (ms n) (prior ms n)) : OrderedChecks i.code i.env (ms n) := by
  refine ⟨?_, inputs.other ms n run limit done⟩
  intro s st f running why stop
  obtain ⟨homes, _, _, _, _, pair, _, refusal, access⟩ := inputs.access ms n run limit done s st f running
  have turn : MemberOwnership.Turn i.code i.env ms n s st f := ⟨run, ⟨running, limit⟩, homes⟩
  exact done.rowProgress turn pair refusal (fun _ _ => access) stop

theorem OrderedInputs.origins {i : Input R} {d : Reading R} (inputs : i.OrderedInputs d)
    {ms n} (run : RunTo i.code i.env ms n) (limit : NoneTaken (ms n))
    (done : i.Done d i.sourceStore (ms n) (prior ms n)) :
    OrderedOrigins d.witness i.src i.env i.start i.base.entry.2.formed (ms n) := by
  refine ⟨?_, inputs.header ms n run limit done⟩
  intro s st f fs running frames
  obtain ⟨_, _, _, _, _, _, boundary, _⟩ := inputs.access ms n run limit done s st f running
  rcases boundary fs frames with ⟨k, j, point, checked⟩ | ends
  · unfold frameRealizes frameRealizesAt at checked
    obtain ⟨⟨c, a, node⟩, found, _⟩ := (Option.any_eq_true _ _).mp checked
    exact .inl ⟨k, j, c, a, node, point, found⟩
  · exact .inr ends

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

theorem chapters (s : i.Static d) (h : i.Local d i.sourceStore)
    (f : i.Formation d) (a : i.Effects d) (b : i.Members d) (t : i.Stops d) (r : i.RowInputs d) :
    ChapterPremises d.witness i.src i.env i.start i.base.entry.2.formed := by
  letI := R.bodyTypes i.src
  have sites := s.siteInputs h.texts
  have rules := h.rules s.basis s.sites
  have ordered := fun m xs (run : Execution i.code i.env (m :: xs)) (none : NoneTaken m) =>
    (orderedHistory (sites.orderedSites s.grounds) rules run none).1
  obtain ⟨D, taken, supply⟩ := b.taken
  have history (m : Event) (reach : Reaches i.code i.env (Machine.start i.code) m) :
      Finished i.code i.env (R.judges i.src) (i.view d) m ∧
      Earlier i.code i.env (R.judges i.src) (i.view d) D m := by
    obtain ⟨xs, ex⟩ := execution_of_reaches reach
    refine fullHistoryWith sites s.grounds rules taken (fun ne => (ne rfl).elim) ?_ ex
    intro u z src prev edge before earlier done cover layers _ cut
    exact memberFacts sites s.grounds prev edge before done cover layers
      (supply u z src prev edge before earlier done cut) cut
  have all (m : Event) (reach : Reaches i.code i.env (Machine.start i.code) m) :=
    (history m reach).1
  have callee : CalleeRows.Inputs i.code (R.typing i.src) :=
    ⟨i.accepts.contexts, s.sites, h.texts, h.once⟩
  have tokens : ∀ f ∈ i.code.code.base.source.fns, FnNamesOf CallProof.InputOperands.Unplaced f :=
    fun f own => CallProof.InputOperands.reads_unplaced h.reads own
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
      origins := by
        intro m xs ex limit
        obtain ⟨ms, run, last, hist⟩ := indexed ex
        subst m
        have now := ordered _ xs ex limit
        exact t.ordered.origins run limit (by rw [hist]; exact now)
      realizes := fun free never => ⟨h.initial.program, h.initial.names, ⟨h.initial.entry, f.activation⟩, h.initial.received.realized h.initial.program h.initial.stack,
        rows never, f.cuts free, ⟨f.creations free, f.host free⟩, f.captures free, h.initial.cells⟩
      holds := fun _ => answers
      afterOverlap := a.afterOverlap
      counted := a.counted
      constants := a.constants
      attempts := a.attempts
      keys := a.keys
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
      types := a.types
      literals := a.literals }
    calls := ⟨fun free => ⟨s.nodes, r.destinations free, r.arguments free⟩, s.structural, s.members, s.cells⟩
    states := {
      laws := h.laws
      sound := h.sound
      inOrder := ⟨fun _ m xs ex none _ => t.source m xs ex none (ordered m xs ex none)⟩
      supplied := fun _ m xs ex none => t.supplied m xs ex none (ordered m xs ex none)
      overlapped := t.overlapped }
    contexts := {
      own7 := s.grounds.own
      facts := fun m frame launch => (all m launch.reached).facts frame launch
      apart := s.grounds.apart
      spared := s.grounds.words
      launchCells := b.cells
      prior := by
        intro ms p _ _ _ _ _
        refine ⟨D, ?_⟩
        intro u v src reach edge _
        have cut : PrefixRoom.Cut i.env u := ⟨PrefixRoom.live edge, PrefixRoom.room reach edge⟩
        exact ⟨(all u reach).order, fun ne => ⟨cut, (history u reach).2 ne cut⟩⟩
      members := fun ms p run endpoint before last cut compare past =>
        let inputs := b.row ms p run endpoint before last cut
        have owners (t : Nat) (lt : t < p) : CallProof.ReturnOwners i.code (i.calls d) i.env ms t :=
          CallProof.HandBackPrivate.owners callee run lt (s.endsAt ms t)
        have laid : CallProof.Laid (R.functions i.src) i.code (i.calls d) :=
          ⟨i.accepts.calls, s.nodes, s.structural, s.members, i.base.supplied⟩
        have causes : CallProof.CausePremises (R.functions i.src) i.code (i.calls d) i.env ms p :=
          ⟨run, laid, s.paths, inputs.controls, fun t lt => CallProof.HandBackSources.of_members (owners t lt)⟩
        have stays : RowsStayLocalIn i.code i.env (ms p) :=
          (Nat.eq_zero_or_pos p).elim (fun zero => by rw [zero, run.1]; exact rowsAtStart _ _)
            (s.stays (fun m reach => (all m reach).order.1) run)
        have basis := s.basis
        ⟨(b.mixed ms p run endpoint before last cut).inputs run laid s.paths s.written basis.values stays .own
            inputs.refs inputs.passed (b.states ms p run endpoint before last cut) basis.made basis.consts basis.cells
            inputs.positions,
          ⟨inputs, run, laid,
            s.paths, s.written, CallProof.WrapperOperands.inputs callee run inputs.refs
              ((b.reads ms p run endpoint before last cut).operands s.whole callee causes tokens
                (s.stays (fun m reach => (all m reach).order.1) run) fun pos =>
                  siteCode_copiesUnnamedIn (c := i.code) s.names sites.plain
                    (s.stays (fun m reach => (all m reach).order.1) run pos)),
            fun t lt => CallProof.HandBackPrivate.source callee run inputs.refs lt (s.endsAt ms t)⟩,
          b.states ms p run endpoint before last cut,
          b.other ms p run endpoint before last cut compare past, b.calls ms p run endpoint before last cut compare past,
          b.copies true ms p run endpoint before last cut compare past, b.copies false ms p run endpoint before last cut compare past,
          b.reserved ms p run endpoint before last cut, b.joint ms p run endpoint before last cut,
          CallProof.callReturnsInside callee run laid s.paths fun t _ => s.endsAt ms t⟩
      places := s.places
      layered := by
        intro m n src reach free step D read
        by_cases none : Before i.code i.env NoneTaken n
        · exact layeredOfNone none (s.places m n src reach free step) _ _
        exact b.layered m n src reach free step none D read
      tellsWaits := s.tellsWaits
      callsWait := s.callsWait
      creations := s.creations
      counted := fun _ _ _ _ _ _ u through => (all u through.1).count
      permitted := s.permitted
      sites := s.sites
      views := s.membersAt
      cells := s.launchCells
      names := s.names
      reduces := b.reduces }
    rows := ⟨r.formed, r.typed, r.references, r.parameters, t.modeled, h.texts, h.once⟩ }

/-- The edges that led to each arrival of an execution that overlaps no members:
each machine of its history has the evidence of its own edges (`Done.edges`),
and the walk that describes an arrival passes over them. -/
theorem arrivalPaths (s : i.Static d) (h : i.Local d i.sourceStore) :
    ArrivalPaths R i.src i.env i.start i.base.entry.2.formed where
  reads := h.reads
  paths := by
    intro _ m xs ex none strand f ready source
    have sites := s.siteInputs h.texts
    have done := (orderedHistory (sites.orderedSites s.grounds) (h.rules s.basis s.sites) ex none).1
    obtain ⟨_, each⟩ := done.edges
    obtain ⟨inputs, walk, _⟩ := done.viewed.1 strand f ready source
    obtain ⟨inside, path⟩ := StateProof.EdgeFacts.pathOn (Machine.asStatements (R.code i.src))
      ⟨i.accepts, h.reads, h.laws⟩ ex none each walk
    exact ⟨_, _, inside, inputs, path⟩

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

/-- The node comes from the boundary. Reads still need evidence about
the values at the corresponding accesses in the original row. -/
def RowValues {R : Reader} (i : Input R) (w : Witness R) : Prop :=
  ∀ m s st f fn j c a node, OrderedFrame i.code i.env m s st f → st.completed = false →
    w.nodeOf f.point = some (fn, j) →
    nodeAt? (R.cells i.src) (R.bodies i.src) (R.answers i.src) fn j = some (c, a, node) →
    (Code.rowAt i.code f.point f.act).attemptsAll st.reach
      (attemptRealizes c (R.bodies i.src) w.nodeOf st.reach (readFrames w.nodeOf st.frames)
        (w.ownVal m f) m.store f.readAct (rowStoreBefore i.code m st f) a node) m.store [] = true →
    RowAnswers (R.cells i.src) st.reach (Code.rowAt i.code f.point f.act)
      (nodeTape (keyWidths (w.ownVal m f)).key c (w.types.runs fn) a node) m.store

/-- Each successful guard read must yield a value of its access kind.
Matching an address alone does not establish this. -/
def GuardValues {R : Reader} (i : Input R) (w : Witness R) : Prop :=
  ∀ m s (st : Strand SourcePt) f fs o hd seen next fn j c a node,
    OrderedAt i.code i.env m → m.ended = none → m.strand? s = some st → st.completed = false →
    st.pending = [] → st.frames = f :: fs → st.mode = .atomic o hd seen next →
    hd.words[seen.length]? = none →
    (hd.held o).any (fun k => m.strands.any fun y => y.id != st.id && y.holding.contains k) = false →
    w.nodeOf f.point = some (fn, j) →
    nodeAt? (R.cells i.src) (R.bodies i.src) (R.answers i.src) fn j = some (c, a, node) →
    node.beginsAtomic = true →
    ∀ p k acc, guardRealizes c (R.bodies i.src) w.nodeOf (readFrames w.nodeOf st.frames)
      (w.ownVal m f) m.store f.readAct a node (.read p k) acc = true →
    ∀ sa, (guardReads (keyWidths (w.ownVal m f)) c a node)[acc.length]? = some sa →
    ∀ value, ({ kind := .read, place := p } : Access).defined m.store (hd.held o) = true →
      m.store.get? p = some value → Kind.admitsAt (R.cells i.src) (accessKind c (w.types.runs fn) sa) value

/-- Use the resumed node's body and this witness's range classification.
The actual row, with its intermediate stores, determines the read order. -/
def HandBackValues {R : Reader} (i : Input R) (w : Witness R) : Prop :=
  ∀ m s st f below tail name (a : MemberAt) n ns,
    OrderedFrame i.code i.env m s st f → st.frames = f :: below :: tail →
    w.memberEnd f.point = some name → f.point.caller = some (.member a) →
    i.code.code.hasMember a = true → f.point.phase = memberReturnPhase →
    MemberControl.returnsTo i.code.code (R.bodies i.src) w.nodeOf f below = true →
    (a.bound.filter fun x => (Place.binding f.act x).outsideCopies) = n :: ns →
    ∃ fn j b, w.nodeOf.memberEnd f.point = some (fn, j) ∧ (R.bodies i.src)[fn]? = some b ∧
      ∀ x ∈ n :: ns, ∀ v, m.store.root? (.binding f.act x) = some v →
        DescribeProof.Loop.ReturnValue b (w.types.runs fn) x v

structure OrderedLaunchParts : Prop where
  handBack : OnLaunch false HandBackValues
  row : OnLaunch false RowValues
  guard : OnLaunch false GuardValues
  statements : OnLaunch false fun i _ => StatementsAreDefined (P := SourcePt) i.code i.env
  guards : OnLaunch false fun i _ => GuardsAreDefined (P := SourcePt) i.code i.env

/-- The same reads suffice before the first launch and after it. -/
theorem orderedReadTapes {R : Reader} (i : Input R) (w : Witness R)
    (h : ChapterPremises w i.src i.env i.start i.base.entry.2.formed)
    (free : RaceFreeRuns i.code i.env) (mode : Schedule i false)
    (returns : HandBackValues i w) (rows : RowValues i w) (guards : GuardValues i w) :
    ReadsWithReturns i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src)
      w.nodeOf w.types (R.functions i.src) (R.layout i.src).site := by
  refine ⟨w.ownVal, w.keyOrigins, ?_, h.ownership.keys free⟩
  intro m s st f fs reach live lookup active pending frames
  have limit : NoneTaken m := mode m reach
  obtain ⟨xs, ex⟩ := execution_of_reaches reach
  have origin := h.ownership.origins m xs ex limit
  constructor
  · intro run
    have running : RunningFrame i.code i.env m s st f := ⟨reach, live, lookup, pending, run, fs, frames⟩
    rcases origin.row s st f fs running frames with ⟨fn, j, c, a, node, point, found⟩ |
        ⟨below, tail, name, stack, ends, marked⟩
    · have tried := h.ownership.attempts free m s st f fn j c a node ⟨running, limit⟩ point found
      exact .inl ⟨fn, j, c, a, node, point, found,
        rows m s st f fn j c a node ⟨running, limit⟩ active point found tried.1⟩
    · have member := h.calls.members.1 f.point name marked
      have returned : MemberControl.returnsTo i.code.code (R.bodies i.src) w.nodeOf f below = true ∧
          HandBackReads (R.cells i.src) (R.bodies i.src) w.types.runs st.reach f.act m.store
            (Code.rowAt i.code f.point f.act) := by
        rcases ends with ⟨empty, ends⟩ | ⟨a, role, placed, phase, resumes, plain, n, ns, u, es, names, steps⟩
        · exact ⟨ends, .inl empty⟩
        · obtain ⟨fn, j, b, _, body, values⟩ :=
            returns m s st f below tail name a n ns
              ⟨running, limit⟩ (by rw [frames, stack]) marked role placed phase resumes names
          have handed := DescribeProof.Loop.handedOfSteps (w := a) steps
          obtain ⟨declared, answers⟩ := handed.readsAt plain h free reach values
          have eq : Code.rowAt i.code f.point f.act =
              Row.handBackEach f.act (a.owner f.act) (n :: ns) := by
            have row := DescribeProof.Loop.returnRow role placed phase f.act
            rw [names] at row
            exact row
          refine ⟨resumes, .inr ⟨a.owner f.act, n, ns, u, es, fn, b, eq, plain, steps, body, declared, ?_⟩⟩
          rw [eq]
          exact answers
      obtain ⟨resumes, reads⟩ := returned
      refine .inr ⟨MemberControl.returnsTo_noNode resumes, reads, ?_⟩
      intro fn j g body site
      have absent : (R.layout i.src).site f.point = none := member.1
      rw [absent] at site
      cases site
  · intro o hd seen next atomic all others
    have words : hd.words[seen.length]? = none := List.getElem?_eq_none_iff.mpr all
    obtain ⟨fn, j, c, a, node, point, found, begins⟩ :=
      origin.header s st f fs o hd seen next live lookup active pending frames atomic words others
    have header := h.ownership.headers free m s st f fs o hd seen next fn j c a node
      ⟨reach, limit⟩ live lookup pending atomic words others frames point found
    refine ⟨fn, j, c, a, node, point, found, begins, ?_⟩
    refine ReadsTyped.test_answers (accs := guardReads (keyWidths (w.ownVal m f)) c a node)
      (fun q k acc ok => ?_) _ [] header.2
    have read := guards m s st f fs o hd seen next fn j c a node
      ⟨reach, limit⟩ live lookup active pending frames atomic words others point found begins q k acc ok
    simp only [guardRealizes] at ok
    obtain ⟨sa, index, matched⟩ := any_witness ok
    refine ⟨sa, index, ?_, read sa index⟩
    intro write
    have kind := (matched_kind (Bool.and_eq_true_iff.mp matched).1).1
    rw [write] at kind
    cases kind

/-- Assemble the four conclusions for one witness, including a run
that stopped before any launch. -/
theorem orderedFactsOfReads {R : Reader} (i : Input R) (w : Witness R)
    (h : ChapterPremises w i.src i.env i.start i.base.entry.2.formed)
    (free : RaceFreeRuns i.code i.env) (mode : Schedule i false)
    (returns : HandBackValues i w) (rows : RowValues i w) (guards : GuardValues i w)
    (statements : StatementsAreDefined (P := SourcePt) i.code i.env)
    (tests : GuardsAreDefined (P := SourcePt) i.code i.env) :
    LaunchedRunFacts w i.src i.env i.start i.base.entry.2.formed := by
  have reads := orderedReadTapes i w h free mode returns rows guards
  exact ⟨typingStopsWithReturns typedRowsEnd h.rows.typed reads,
    valuesWithReturns typedRowsEnd h.rows.typed reads (h.calls.realizes free) rfl, statements, tests⟩

#print axioms orderedFactsOfReads

theorem OrderedLaunchParts.readTapes (p : OrderedLaunchParts) :
    OnLaunch false fun {R} i w =>
      ReadsWithReturns i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src)
        w.nodeOf w.types (R.functions i.src) (R.layout i.src).site := by
  intro R i w h free launched mode
  exact orderedReadTapes i w h free mode (p.handBack i w h free launched mode)
    (p.row i w h free launched mode) (p.guard i w h free launched mode)

theorem OrderedLaunchParts.parts (p : OrderedLaunchParts) (rows : TypedRowsEnd) : LaunchParts false where
  typing := fun i w h free launched mode =>
    typingStopsWithReturns rows h.rows.typed (p.readTapes i w h free launched mode)
  values := fun i w h free launched mode =>
    valuesWithReturns rows h.rows.typed (p.readTapes i w h free launched mode) (h.calls.realizes free) rfl
  statements := p.statements
  guards := p.guards

theorem inOrder (p : LaunchParts false) : InOrderGroupsGiveFacts :=
  fun _ src permits env start base w accepts direct =>
    p.combine ⟨src, permits, env, start, base, accepts, direct⟩ w

theorem afterOverlap (p : LaunchParts true) : OverlappedGroupsGiveFacts :=
  fun _ src permits env start base w accepts direct =>
    p.combine ⟨src, permits, env, start, base, accepts, direct⟩ w

/-- Program formation and the point layout are independent of which
caller storage is present. Cell laws come from the corresponding view. -/
structure Input.EntryLayout {R : Reader} (i : Input R) : Prop where
  program : programFormed (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true
  names : namesFormed (R.bodies i.src) = true

theorem Input.EntryLayout.initial {R : Reader} {i : Input R} {d : Reading R}
    (layout : i.EntryLayout) (s : i.Static (i.startReading d)) :
    i.Initial (i.startReading d) := by
  letI := R.bodyTypes i.src
  obtain ⟨b, inputs, first, positive, shape, modes, entry⟩ := s.process
  have cells := s.lawful ((i.startReading d).views.name 0) ((i.startReading d).views.node 0 0)
  rw [s.views.agree.cells] at cells
  obtain ⟨_, _, _, _, initial, _⟩ := Input.initialReading (i := i) (d := d)
    layout.program layout.names entry cells first positive shape modes
  exact initial

#print axioms Input.EntryLayout.initial

/-- The ordered prefix and the full execution share this initial machine. -/
theorem Input.EntryLayout.history {R : Reader} {i : Input R} {d : Reading R}
    (layout : i.EntryLayout) (s : i.Static (i.startReading d))
    (steps : i.LocalSteps (i.startReading d) i.sourceStore) :
    i.Local (i.startReading d) i.sourceStore :=
  ⟨steps, layout.initial (d := d) s⟩

structure Pieces (R : Reader) (read : Input R → Reading R) : Prop where
  typed : TypedRowsEnd
  ordered : OrderedLaunchParts
  taken : LaunchParts true
  layout : ∀ i : Input R, i.EntryLayout
  static : ∀ i : Input R, i.Static (i.startReading (read i))
  history : ∀ i : Input R, i.LocalSteps (i.startReading (read i)) i.sourceStore
  formation : ∀ i : Input R, i.Formation (i.startReading (read i))
  effects : ∀ i : Input R, i.Effects (i.startReading (read i))
  members : ∀ i : Input R, i.Members (i.startReading (read i))
  stops : ∀ i : Input R, i.Stops (i.startReading (read i))
  rows : ∀ i : Input R, i.RowInputs (i.startReading (read i))

variable {R : Reader} {read : Input R → Reading R}

theorem safetyAt (p : Pieces R read) (i : Input R) :
    R.NeverStuckAt i.src i.env i.start ∧ R.FactsHoldAt i.src i.env i.start ∧ R.RaceFreeAt i.src i.env i.start := by
  have history := (p.layout i).history (d := read i) (p.static i) (p.history i)
  have chapters := Input.chapters (p.static i) history (p.formation i)
    (p.effects i) (p.members i) (p.stops i) (p.rows i)
  exact chaptersGiveSafety ownershipStepsProgress CallProof.callStepsProgress HolderOrder.chapterTwelveRaceFree
    p.typed (inOrder (p.ordered.parts p.typed)) (afterOverlap p.taken) R i.src i.permits i.env i.start i.base
    i.accepts i.direct ⟨(i.startReading (read i)).witness, chapters⟩ (Input.arrivalPaths (p.static i) history)

theorem neverStuck (p : Pieces R read) : R.NeverStuck :=
  fun src accepted direct permits env start base => (safetyAt p ⟨src, permits, env, start, base, accepted, direct⟩).1

theorem factsHold (p : Pieces R read) : R.FactsHold :=
  fun src accepted direct permits env start base => (safetyAt p ⟨src, permits, env, start, base, accepted, direct⟩).2.1

theorem raceFree (p : Pieces R read) : R.RaceFree :=
  fun src accepted direct permits env start base => (safetyAt p ⟨src, permits, env, start, base, accepted, direct⟩).2.2

end Kernel.SafetyAssembly

namespace Kernel.SafetyAssembly.Input
open ReadProgram

attribute [local irreducible] ReadProgram.project

/-- The reverse lookup checked by nodeOf bounds the selected node
in the body read from the very same part. -/
private theorem mappedBody {g : ReadProgram.Given} {std : Modules.DirId} {src : SourceProgram}
    (ok : (reader g std).Accepts src) {pt : SourcePt} {k j : Nat}
    (node : (ReadProgram.project g src).code.nodeOf (ReadProgram.project g src).calls.points.bodies pt = some (k, j)) :
    ∃ b, ((reader g std).bodies src)[k]? = some b ∧ j < b.nodes.length := by
  obtain ⟨_, part, get⟩ := node_name (r := ReadProgram.project g src) node
  refine ⟨part.body, part_body (functions_read (calls_read ok)).2.1 get, ?_⟩
  unfold SiteCode.nodeOf at node
  obtain ⟨⟨a, n⟩, _, rest⟩ := Option.bind_eq_some_iff.mp node
  obtain ⟨_, back, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  change (ReadProgram.project g src).code.sourceAtNode (ReadProgram.project g src).calls.points.bodies _ _ = some _ at back
  unfold SiteCode.sourceAtNode at back
  rw [get] at back
  simp [guard] at back
  obtain ⟨_, checked, _⟩ := Option.bind_eq_some_iff.mp back
  split at checked
  · assumption
  · cases checked

variable {g : ReadProgram.Given} {std : Modules.DirId}

/-- The entry point, signature, modes and nonempty body all follow from
one accepted reading. The caller supplies neither a body nor a point. -/
theorem acceptedProcess (i : Input (reader g std)) (d : Reading (reader g std))
    (nodes : d.nodes.node = (ReadProgram.project g i.src).code.nodeOf
      (ReadProgram.project g i.src).calls.points.bodies) : i.ProcessReading d := by
  obtain ⟨sig, named, _⟩ := i.base.entry.1
  obtain ⟨_, _, _, b, _, _, _, _, _, first, shape, _, modes⟩ := acceptedProcessBody i.accepts named
  have atEntry := entry_node i.accepts
  have entry : d.nodes (Code.entry i.code) = some (0, 0) := by
    change d.nodes.node (Code.entry ((reader g std).code i.src) : SourcePt) = some (0, 0)
    rw [nodes]
    exact atEntry
  obtain ⟨other, get, positive⟩ := mappedBody i.accepts atEntry
  have eq := Option.some.inj (get.symm.trans first)
  subst other
  refine ⟨b, _, first, positive, shape, ?_, entry⟩
  intro s hs
  have same := Option.some.inj (hs.symm.trans named)
  subst s
  exact modes

theorem acceptedInitial (i : Input (reader g std)) (d : Reading (reader g std))
    (layout : i.EntryLayout)
    (nodes : d.nodes.node = (ReadProgram.project g i.src).code.nodeOf
      (ReadProgram.project g i.src).calls.points.bodies) : i.Initial (i.startReading d) := by
  obtain ⟨_, _, first, positive, shape, modes, entry⟩ := i.acceptedProcess d nodes
  obtain ⟨_, _, _, _, initial, _⟩ := initialReading (i := i) (d := d)
    layout.program layout.names entry (lawful_cells i.accepts) first positive shape modes
  exact initial

#print axioms acceptedProcess
#print axioms acceptedInitial

end Kernel.SafetyAssembly.Input
