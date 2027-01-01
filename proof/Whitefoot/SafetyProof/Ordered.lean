module

public import Whitefoot.SafetyProof.OwnReadStore
public import Whitefoot.CreationTypes
public import Whitefoot.EntryHandleTypes
public import Whitefoot.EntryOccurrences
public import Whitefoot.EntryWritePlaces
public import Whitefoot.FrozenBorrow
public import Whitefoot.SafetyProof.History
public import Whitefoot.SafetyProof.CallPrefix
public import Whitefoot.SafetyProof.Composition
public import Whitefoot.SafetyProof.EdgeFacts
public import Whitefoot.SafetyProof.RunCovered
public import Whitefoot.OwnProofs.MemberConclusions
public import Whitefoot.OwnProofs.MemberRelation
public import Whitefoot.MemberSteps
public import Whitefoot.DescribeProof.Prefix
public import Whitefoot.DescribeProof.StartsPrecede

/-! # The ordered part of the safety construction

The running-row condition is separated into the points it preserves and
the two ways to read a row. In particular the empty member return need
not have a node. -/

@[expose] public section


namespace Kernel.SafetyAssembly
open PrefixInduction ReadyArrivalsProof

section Rows
variable {C P T : Type} [Code C P] [PointReading P] [DecidableEq T]

structure RowEvidence (c : C) (env : Env) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool)
    (prog : OwnProgram T) (nodes : NodeMap P T) (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop where
  points : ∀ s st f, RunningFrame c env m s st f →
    PointsStay f (execRow st.reach (Code.rowAt c f.point f.act) m.store [])
  /-- The row belongs to no call of a supplied window operation. -/
  ordinary : ∀ s st f rest, RunningFrame c env m s st f → st.frames = f :: rest → appliesNoWindow c f rest = true
  control : ∀ s st f rest, RunningFrame c env m s st f → st.frames = f :: rest →
    (∃ fn j, nodes f.point = some (fn, j) ∧
      frameRealizes tc (val m f) prog nodes pr fn j m.store (rowStoreBefore c m st f) f rest
        (m.counts f.origin).started (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true ∧
      joinsTakeUnboundStarts m f (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true) ∨
    ∃ below tail, rest = below :: tail ∧ MemberControl.ends nodes f below (Code.rowAt c f.point f.act) = true

theorem rowEvidence_iff {c : C} {env : Env} {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
    {prog : OwnProgram T} {nodes : NodeMap P T} {val : Machine P → Frame P → Valuation} {m : Machine P} :
    RowEvidence c env tc pr prog nodes val m ↔ RowsRealize c env tc pr prog nodes val m := by
  constructor
  · exact fun h s st f rest run stack => ⟨⟨h.points s st f run, h.ordinary s st f rest run stack⟩, h.control s st f rest run stack⟩
  · intro rows
    refine ⟨?_, fun s st f rest run stack => (rows s st f rest run stack).1.2,
      fun s st f rest run stack => (rows s st f rest run stack).2⟩
    intro s st f run
    obtain ⟨rest, stack⟩ := run.2.2.2.2.2
    exact (rows s st f rest run stack).1.1
end Rows

/-- Choices shared by the chapters at one accepted input. The code layout,
operands, views at launches and targets come from the same projections. -/
structure Reading (R : Reader) where
  nodes : NodeMap SourcePt R.BodyTy
  views : ViewMap
  inMember : SourcePt → Option String
  memberEnd : SourcePt → Option String
  keyOrigins : KeyOrigins
  ownVal : Machine SourcePt → Frame SourcePt → Valuation
  callVal : Machine SourcePt → Frame SourcePt → Valuation
  targets : Machine SourcePt → Frame SourcePt → Nat × String → Option Sel
  variant : R.BodyTy → Owned → Option String
  okTag : Nat
  errTag : Nat
  types : SourceTypes R.BodyTy
  launch : LaunchReading SourcePt R.OverlapPlace R.BodyTy
  entry : EntryCall R.BodyTy
  states : SourcePt → OverlapAt R.BodyTy

variable {R : Reader}

def Reading.witness (d : Reading R) : Witness R :=
  ⟨d.nodes, d.views, d.inMember, d.memberEnd, d.keyOrigins, d.ownVal, d.callVal, d.targets, d.variant,
    d.okTag, d.errTag, d.types, d.launch⟩

structure Input (R : Reader) where
  src : SourceProgram
  permits : HostPermits
  env : Env
  start : EntryStart
  base : R.TrustedBase permits src env start
  accepts : R.Accepts src

namespace Input
variable (i : Input R) (d : Reading R)

abbrev code := R.started i.src i.start i.base.entry.2.formed
abbrev view := d.witness.launchReading i.src
abbrev real := d.witness.realized i.src i.env i.start i.base.entry.2.formed
abbrev calls := d.witness.realization i.src

def reading : RunReading SourcePt R.OverlapPlace R.BodyTy :=
  ⟨R.views i.src, d.states, d.launch.loc, d.callVal, d.targets⟩

abbrev Event := Machine SourcePt
abbrev Path := List Event
/-- The original realization is needed only at ordinary points with
no suspended member. A launch itself can have an ordinary predecessor. -/
abbrev Rows (m : Event) :=
  (∀ st ∈ m.strands, ∀ f ∈ st.frames, f.point.inside = none) →
  (∀ s st f, RunningFrame i.code i.env m s st f → f.point.caller = none) →
  RowEvidence i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src) d.nodes d.ownVal m
abbrev RawAnswers (m : Event) :=
  ProvesHoldsAt i.code i.env (R.cells i.src) (R.answers i.src) d.nodes d.ownVal m
/-- What the edges at this machine and at each before it read, as the source's
statements have them, with one choice of the activations' effect rows. -/
abbrev Edges (m : Event) (xs : Path) :=
  ∃ track : ActId → StateProof.FormalTracking, ∀ u ys, (u :: ys) <:+ m :: xs →
    StateProof.ViewedEdges R i.src track (Machine.asStatements (R.code i.src)) u ys
abbrev Seen (m : Event) (xs : Path) :=
  EdgesSeen R i.src (m.asStatements (R.code i.src)) (xs.map (Machine.asStatements (R.code i.src)))
abbrev Coverage (m : Event) (xs : Path) :=
  ArrivalsCoveredIn (R.setting i.src) (R.symbolic i.src) (R.derives i.src) (R.history i.src)
    (R.symbolic i.src).joinOf (R.symbolic i.src).preds (R.symbolic i.src).opens referentBinding SPt.of
    (R.InSource i.src) ((m :: xs).map (Machine.asStatements (R.code i.src)))

/-- This is a case distinction inside the induction. When some frame
reads its starter's activation we need the member version from #2253. -/
def OwnReads (m : Event) : Prop :=
  ∀ u, PassesThrough i.code i.env m u → ∀ s st f, RunningFrame i.code i.env u s st f → f.readAct = f.act

/-- Only the store is projected. Running frames and valuations still
belong to the original machine. -/
abbrev sourceStore (m : Event) := (m.asStatements (R.code i.src)).store

def AnswersAt (store : Store) (m : Event) : Prop :=
  ∀ s st f k j, RunningFrame i.code i.env m s st f → d.nodes f.point = some (k, j) →
    ∀ v, KeyVals (d.ownVal m f) v → ∀ q, R.answers i.src k j q = true →
      q.answerHolds (R.cells i.src) v store f.readAct = true

/-- OwnReads concerns every predecessor, so the member branch remains
available on continuations after the member has returned. -/
structure Answers (read : Event → Store) (m : Event) : Prop where
  plain : i.OwnReads m → i.RawAnswers d m
  changed : i.OwnReads m → read m ≠ m.store → i.AnswersAt d (read m) m
  member : ¬ i.OwnReads m → i.AnswersAt d (read m) m

abbrev AtTurn (ms : Nat → Event) (n : Nat) :=
  letI := R.bodyTypes i.src
  CallProof.CallsAt (R.functions i.src) i.code (i.calls d) (R.judges i.src) (i.reading d) i.env d.entry
    (R.cells i.src) (R.answers i.src) d.nodes.node d.ownVal ms n

abbrev Arriving (ms : Nat → Event) (n : Nat) :=
  letI := R.bodyTypes i.src
  CallProof.CallArrival (R.functions i.src) i.code (i.calls d) (R.judges i.src) (i.reading d) i.env d.entry
    (R.cells i.src) (R.answers i.src) d.nodes.node d.ownVal ms n

abbrev Basis :=
  letI := R.bodyTypes i.src
  CallProof.CallBasis (R.functions i.src) i.code (i.calls d) d.entry (R.cells i.src) (R.answers i.src)
    d.views d.nodes.node d.ownVal

/-- Use each machine's own renaming, including on the other side of a
member return. The producer still has to identify the selected place.
In particular, equal read activations alone do not imply equal reads. -/
def SelectedReads (m : Event) (xs : Path) : Prop :=
  ∀ u ∈ m :: xs, (R.code i.src).sites.isEmpty = false → ∀ p : Place,
    (u.asStatements (R.code i.src)).store.get? (p.renamed (viewNames u.running)) =
      (u.store.get? p).map (Held.renamed (viewNames u.running))

theorem selectedReads (m : Event) (xs : Path) : i.SelectedReads m xs := by
  intro u _ sites p
  rw [Machine.asStatements, sites]
  exact Store.get?_renamed (viewNames_injective u.running) u.store p

/-- A call fixes the names used to recall its arguments. A later launch
can change the active members without changing what this call passed. -/
def MemberCalls (read : Event → Store) (ms : Nat → Event) (n : Nat) : Prop :=
  letI := R.bodyTypes i.src
  ∀ j s st g act gn k gf gb site callee entry args dests resume store evs,
    j < n → BeginsAt i.code i.env (ms j) s st g (ms (j + 1)) act →
    AtNode (R.functions i.src) (i.calls d) g.point gn k gf gb →
    (gb.node k).callSite? = some site → (R.functions i.src).fn? site.callee = some callee →
    execRow st.reach (Code.rowAt i.code g.point g.act) (ms j).store [] =
      .ok store evs (.call entry args dests resume) →
    ∃ child next rest, (ms (j + 1)).strand? s = some next ∧ next.frames = child :: rest ∧
      child.act = act ∧ child.point = entry ∧
      ∀ x paths, callee.boundary.argument site.args x = some (.ref paths) →
        let names := viewNames (ms j).running
        let o := R.nodeStates i.src gn k
        let val := d.callVal (ms j) g
        let targets := d.targets (ms j) g
        ∃ a ∈ paths, ∃ (u : Sel) (keys : List Place) (viewed initial : Sel),
          args.lookup x = some (u.capture keys) ∧
          rootSel (ms (j + 1)).store child.act (.refParam x) = some u ∧
          viewed.capture [] = (u.capture []).renamed names ∧
          o.selected val (read (ms j)) g.readAct targets a = some initial ∧
          viewed.IsPrefix initial ∧
          ∀ t, j < t → t ≤ n → InUse i.code i.env ms t act → ParamKept (ms t) callee.boundary x →
            let recalled := Store.recall (read (ms j)) ((ms t).store.renamed names) g.readAct
            ∃ l later, o.resolve a = some l ∧
              l.heldAt o.tc val recalled g.readAct targets = true ∧
              l.targetHeld o.tc val recalled g.readAct targets = true ∧
              l.select o.tc val recalled g.readAct targets = some later ∧ viewed.IsPrefix later

/-- Ordered members read the launcher's bindings. These are the local
inputs for #2253, including the suffix after a member has returned. -/
structure MemberTurn (read : Event → Store) (ms : Nat → Event) (n : Nat) : Prop where
  state : ∀ s st f k j, RunningFrame i.code i.env (ms n) s st f → d.nodes f.point = some (k, j) →
    ∀ v, KeyVals (d.ownVal (ms n) f) v → ∀ q, q.isApart = false → R.answers i.src k j q = true →
      q.holds (R.cells i.src) v (read (ms n)) f.readAct = true
  apart : letI := R.bodyTypes i.src;
    ∀ s st f fn j b, RunningFrame i.code i.env (ms n) s st f →
      (i.calls d).site f.point = some (fn, j) → (R.functions i.src).fn? fn = some b →
      ∀ v, KeyVals (d.callVal (ms n) f) v →
        RowApartOn (ParamKept (ms n) b.boundary) b.boundary (R.nodeStates i.src fn j) v (read (ms n)) f.readAct
  paths : i.MemberCalls d read ms n
  selected : letI := R.bodyTypes i.src;
    EntryCallKeptAt i.code i.env (R.functions i.src) (i.calls d) d.entry ms n
  judged : letI := R.bodyTypes i.src;
    CallsJudgedTrulyAt i.code i.env (R.functions i.src) (i.calls d) (ms n)
  ranges : letI := R.bodyTypes i.src;
    RowRangesApartHoldsAt i.code i.env (R.functions i.src) (i.calls d) (ms n)
  own : OwnEntriesApartHoldsAt i.code i.env (R.functions i.src) (i.calls d) (ms n)

def KeptAt (store : Store) (m : Event) : Prop :=
  letI := R.bodyTypes i.src
  ∀ s st f fn j b, RunningFrame i.code i.env m s st f →
    (i.calls d).site f.point = some (fn, j) → (R.functions i.src).fn? fn = some b →
    RowApartOn (ParamKept m b.boundary) b.boundary (R.nodeStates i.src fn j) (d.callVal m f) store f.readAct

variable {read : Event → Store}

theorem MemberTurn.kept {i : Input R} {d : Reading R} {ms n} (h : i.MemberTurn d read ms n) :
    i.KeptAt d (read (ms n)) (ms n) :=
  fun s st f fn j b run site body => h.apart s st f fn j b run site body _ (KeyVals.refl _)

theorem MemberTurn.answers {i : Input R} {d : Reading R} {ms n} (h : i.MemberTurn d read ms n)
    (B : i.Basis d) (run : RunTo i.code i.env ms n) (none : NoneTaken (ms n)) : i.AnswersAt d (read (ms n)) (ms n) := by
  letI := R.bodyTypes i.src
  intro s st f k j running node v keys q yes
  cases ap : q.isApart with
  | false =>
    rw [Query.answer_nonapart ap]
    exact h.state s st f k j running node v keys q ap yes
  | true =>
    cases q with
    | apart a b =>
      have site := B.alike.site _ _ _ node
      obtain ⟨_, g, _, at_, _⟩ := B.laid.began B.paths.selfTail run running site
      have row : rowApart g.boundary (R.nodeStates i.src (d.views.name k) (d.views.node k j)) a b = true :=
        (B.alike.answers _ k j g (.apart a b) node at_.fn).symm.trans yes
      have same : d.callVal (ms n) f = d.ownVal (ms n) f := B.alike.values (ms n) f
      rw [← same] at keys
      have holds := CallProof.rowAnswer (h.apart s st f _ _ g running site at_.fn v keys)
        (fun _ _ _ _ => ⟨.inr none, .inr none⟩) row
      have cells : (R.nodeStates i.src (d.views.name k) (d.views.node k j)).tc = R.cells i.src := B.alike.cells k j
      rwa [cells] at holds
    | _ => cases ap

def Plain (m : Event) (xs : Path) : Prop :=
  ∀ u ∈ m :: xs, u.CallsOnly (R.code i.src)

/-- Each local producer describes only this arrival. For a member, the
source and the actual history have the same suffix, with renamed roots. -/
structure MemberArrival (m : Event) (xs : Path) : Prop where
  launch : ∀ s f, Ready (m.asStatements (R.code i.src)) s f → R.InSource i.src f.point →
    Reader.StepFrom m xs s (R.code i.src).launchesRun →
    R.StrandDescribed i.src (m.asStatements (R.code i.src)) (xs.map (Machine.asStatements (R.code i.src))) s f
  loop : ∀ s f, Ready (m.asStatements (R.code i.src)) s f → R.InSource i.src f.point →
    Reader.StepFrom m xs s (R.code i.src).loopStep →
    R.StrandDescribed i.src (m.asStatements (R.code i.src)) (xs.map (Machine.asStatements (R.code i.src))) s f
  inner : ∀ s f, Ready (m.asStatements (R.code i.src)) s f → R.InSource i.src f.point →
    ¬ Reader.StepFrom m xs s (R.code i.src).launchesRun → ¬ Reader.StepFrom m xs s (R.code i.src).loopStep →
    R.StrandDescribed i.src (m.asStatements (R.code i.src)) (xs.map (Machine.asStatements (R.code i.src))) s f
  objects : R.ObjectStatesHold i.src i.env i.start (m :: xs)

structure Done (read : Event → Store) (m : Event) (xs : Path) : Prop where
  viewed : R.DescribedAsSource i.src i.env i.start (m :: xs)
  plain : i.Plain m xs → R.Described i.src i.env i.start (m :: xs) ∧ CallsTake R i.src i.env i.start m xs
  live : m.statementsLive
  edges : i.Edges m xs
  covered : i.Coverage m xs
  answers : i.Answers d read m
  rows : i.Rows d m
  members : ¬ i.OwnReads m → ∀ ms n, RunTo i.code i.env ms n → ms n = m → prior ms n = xs → i.MemberTurn d read ms n
  turns : i.OwnReads m → ∀ ms n, RunTo i.code i.env ms n → ms n = m → prior ms n = xs → i.AtTurn d ms n

/-- The #2143 connection at a particular access. The caller supplies
the selection made by the actual row. Capture also compares the base
of an empty range, the key flag and the order of the selected places. -/
def SelectionAt (m : Event) (f : Frame SourcePt) (v : Valuation)
    (p : RPlace R.BodyTy) (actual : Sel) : Prop :=
  ∃ viewed, concretize (R.cells i.src) v (i.sourceStore m) f.readAct p = some viewed ∧
    viewed.capture [] = (actual.capture []).renamed (viewNames m.running)

/-- Give the ownership consumer the same indexed history that supplied
the source answer, including a suffix after the last return. -/
theorem Done.forMember {i : Input R} {d : Reading R} {ms : Nat → Event} {n : Nat}
    (done : i.Done d i.sourceStore (ms n) (prior ms n))
    (run : RunTo i.code i.env ms n) (other : ¬ i.OwnReads (ms n)) :
    i.AnswersAt d (i.sourceStore (ms n)) (ms n) ∧
    i.KeptAt d (i.sourceStore (ms n)) (ms n) ∧
    i.SelectedReads (ms n) (prior ms n) :=
  ⟨done.answers.member other, (done.members other ms n run rfl rfl).kept, i.selectedReads _ _⟩

abbrev Past (read : Event → Store) (m : Event) :=
  Before i.code i.env (Histories i.code i.env (fun u ys =>
    i.Done d read u ys ∧ Prior i.code i.env (R.judges i.src) (i.view d) u)) m

section Entry
variable {Ty : Type} [DecidableEq Ty]

/-- In particular, the safety of writing through an argument with
respect to selector keys needs evidence separate from StartFormed. -/
structure ReceivedArgs (tc : TypeCells Ty) (s : Store) (rt : Root → Option Ty) (b : Body Ty) (act : ActId)
    (args : List (String × Held)) (support : String → Held → Prop) : Prop where
  names : args.map Prod.fst = b.boundNames
  copies : entriesPaired b args = true
  selections : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ v, (x, v) ∈ args →
    ∃ z, v.sel? = some z ∧ argPlaced tc s rt b x t z = true
  values : ArgumentValues tc s rt b args support
  apart : rowsApartHeld s b act = true
  keys : entryKeysApart s b act

theorem ReceivedArgs.inputs {tc : TypeCells Ty} {s : Store} {rt : Root → Option Ty}
    {b : Body Ty} {act : ActId} {args : List (String × Held)} {support : String → Held → Prop}
    (a : ReceivedArgs tc s rt b act args support) :
    EntryInputs tc s rt b act args support :=
  ⟨a.names, a.copies, a.selections, a.values, a.apart⟩

/-- Construct the initial frame and the argument check before any write.
A saved copy has the source of its formal at entry. Only a formal used by
the row needs that source protected against the row's writes. -/
theorem ReceivedArgs.firstFrame {C P : Type} [Code C P] {run : SeqRun C P Ty}
    {b : Body Ty} {constants : List (String × Ty × Owned)}
    {ct : String → Ty} {ot : Nat → Ty}
    (a : ReceivedArgs run.tc (Machine.start run.code : Machine P).store
      (stackRootTy run.prog run.nodeOf [] (Machine.start run.code : Machine P).store) b
      (Code.entryStart (P := P) run.code).act (Code.entryStart (P := P) run.code).args
      (fun _ h => ∀ q ∈ h.selectors, selectorBacked ((Machine.start run.code : Machine P).store.get? q) = true))
    (here : run.At (Machine.start run.code : Machine P))
    (body : run.prog[0]? = some b) (rows : rowsOnRefParams run.prog = true)
    (typed : StartTyped run.tc (some b) constants (Code.entryStart (P := P) run.code) ct ot)
    (kept : FrozenKept b (Code.entryStart (P := P) run.code))
    (decl : ∀ x v, (x, v) ∈ (Code.entryStart (P := P) run.code).caller →
      stackRootTy run.prog run.nodeOf [] (Machine.start run.code : Machine P).store
        (.binding ([], 0) x) = some (ct x)) (val : Valuation) :
    let m : Machine P := Machine.start run.code
    let start := Code.entryStart (P := P) run.code
    let rt := stackRootTy run.prog run.nodeOf [] m.store
    EntryAnchors.InitialFrame run.tc val m.store m.trace rt b start ∧
    EntriesTyped.FrameBindings run.tc m.store rt b start.act (entryState b) ∧
    CallWrites.Checked (CallWrites.starting here b) (StartState.before (P := P) run.code) start.args rt ∧
    ∀ x t, (x, t, BindMode.ref) ∈ b.params →
      ∃ h, (x, h) ∈ start.args ∧ (entryName x, h) ∈ start.args ∧
        EntryAnchors.Supports b start m.store x h ∧
        (b.inRow x = true → LiveSupport run.lent m.store x h) := by
  obtain ⟨frame, bindings, inherited⟩ :=
    HandleOrigin.external_entry (c := run.code) typed kept decl a.inputs val
  refine ⟨frame, bindings, CallWrites.external_checked (R := run) here body rows a.inputs a.keys kept, ?_⟩
  intro x t param
  obtain ⟨h, _, arg, copy, _, _, source, _⟩ := inherited x t param
  refine ⟨h, arg, copy, source, fun used => ?_⟩
  change LiveSupport (lentObjects run.prog[0]? (Code.entryStart (P := P) run.code)) _ x h
  rw [body]
  exact EntryAnchors.live_of_used kept param arg used source.1

/-- The physical observation and the row must refer to the same
entry signature. Keep the direct proofs available for readers whose
comparison does not expose the observation. -/
def EntryWrites (b : Body R.BodyTy) : Prop :=
  (∀ sig, R.entrySig i.src = some sig →
    ∀ q ∈ startWrites b i.start, EntryWriteObserved (R.setting i.src) sig
      (arrivalRead (R.setting i.src) (R.history i.src) referentBinding none []
        (R.entryFrame i.src i.start) (R.startOf i.src i.start)) q) ∨
  (∀ q ∈ writeEntryPlaces (Machine.start i.code).store b i.start.act,
    (∀ x, q.root ≠ .constant x) ∧ ∀ o, q.root ≠ .frozen o)

/-- The witness must read a single admissible choice of caller and
object declarations. Merely knowing that some typing exists does not
identify that choice with the node map. -/
structure Received : Prop where
  domain : ∀ x t, d.nodes.caller x = some t → ∃ v, (x, v) ∈ i.start.caller
  declarations : ∃ ct ot, StartTyped (R.cells i.src) (R.bodies i.src)[0]? ((R.bodies i.src).constants (Code.consts (R.code i.src))) i.start ct ot ∧
    StatesMeet (σ := R.setting i.src) (R.ownType i.src) (R.history i.src (R.startOf i.src i.start).trace)
      (R.startOf i.src i.start).store i.start ot ∧
    (∀ x v, (x, v) ∈ i.start.caller → d.nodes.caller x = some (ct x)) ∧
    (∀ k x, i.start.objects[k]? = some x → d.nodes.object k = some (ot k))
  writes : ∀ b, (R.bodies i.src)[0]? = some b → i.EntryWrites b
  args : ∀ b, (R.bodies i.src)[0]? = some b → ReceivedArgs (R.cells i.src) (Machine.start i.code).store
    (stackRootTy (R.bodies i.src) d.nodes [] (Machine.start i.code).store) b i.start.act i.start.args
    (LiveSupport (lentObjects (R.bodies i.src)[0]? i.start) (Machine.start i.code).store)

theorem Received.objects {i : Input R} {d : Reading R} (e : i.Received d) :
    EntryObjects i.code (R.cells i.src) (R.bodies i.src) d.nodes := by
  obtain ⟨ct, ot, typed, _, caller, objects⟩ := e.declarations
  have types : EntryCreationTypes i.start d.nodes ot (i.start.creations d.nodes.object) :=
    EntryCreationTypes.canonical objects
  exact HandleOrigin.entry_objects (callerTy := ct) (objectTy := ot)
    typed types caller fun b found => (e.args b found).names

/-- Recover the formal that protects a frozen target or selector, including
when the observed binding is the saved entry copy. This uses the declarations
of the reading and does not require the stack access restriction. -/
theorem Received.frozen_source {i : Input R} {d : Reading R} (e : i.Received d)
    {b : Body R.BodyTy} (found : (R.bodies i.src)[0]? = some b)
    {x : String} {h : Held} (arg : (x, h) ∈ i.start.args) (ref : h.targets.isSome = true)
    {p : Place} (part : p ∈ h.targets.getD [] ∨ p ∈ h.support.places)
    {o : ObjId} (root : p.root = .frozen o) :
    ∃ y t, (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) ∧ (y, h) ∈ i.start.args ∧
      HandleKept i.start (if b.inRow y then startWrites b i.start else []) o := by
  obtain ⟨ct, ot, typed, meets, _, _⟩ := e.declarations
  have formed := i.base.entry.2
  have same : StartFormed (R.cells i.src) (R.bodies i.src)[0]? i.start
      (StatesMeet (σ := R.setting i.src) (R.ownType i.src) (R.history i.src (R.startOf i.src i.start).trace)
        (R.startOf i.src i.start).store i.start) ((R.bodies i.src).constants (Code.consts (R.code i.src))) :=
    ⟨formed.formed, formed.kept, ct, ot, typed, meets⟩
  rw [found] at same
  exact same.frozen_source (e.args b found).names (e.args b found).copies arg ref part root

/-- The saved binding uses the original formal's selection check. Its frozen
root and the declaration used by that check have the same object index. -/
theorem Received.frozen_selection {i : Input R} {d : Reading R} (e : i.Received d)
    {b : Body R.BodyTy} (found : (R.bodies i.src)[0]? = some b)
    {x : String} {h : Held} (arg : (x, h) ∈ i.start.args) (ref : h.targets.isSome = true)
    {p : Place} (part : p ∈ h.targets.getD [] ∨ p ∈ h.support.places)
    {o : ObjId} (root : p.root = .frozen o) :
    ∃ ct ot k obj y t, StartTyped (R.cells i.src) (R.bodies i.src)[0]? ((R.bodies i.src).constants (Code.consts (R.code i.src))) i.start ct ot ∧
      o = ([], k) ∧ i.start.objects[k]? = some obj ∧ obj.kind = .frozen ∧
      d.nodes.object k = some (ot k) ∧ startRootTy ((R.bodies i.src).constants (Code.consts (R.code i.src))) ct ot p.root = some (ot k) ∧
      (y, t, BindMode.ref) ∈ b.params ∧ (x = y ∨ x = entryName y) ∧ (y, h) ∈ i.start.args ∧
      startSelects (R.cells i.src) ((R.bodies i.src).constants (Code.consts (R.code i.src))) i.start ct ot b y t h = true ∧
      HandleKept i.start (if b.inRow y then startWrites b i.start else []) o ∧
      ∃ links, FrozenBorrow.EntryChain i.start (if b.inRow y then startWrites b i.start else []) links o ∧
        ∀ l ∈ links, l.atStore (Machine.start i.code).store := by
  obtain ⟨ct, ot, typed, _, _, objects⟩ := e.declarations
  obtain ⟨y, t, param, which, direct, kept⟩ := e.frozen_source found arg ref part root
  have admits := i.base.entry.2.formed.refs (x, h) arg p part
  rw [root] at admits
  obtain ⟨k, obj, index, get, kind⟩ := admits
  refine ⟨ct, ot, k, obj, y, t, typed, index, get, kind, objects k obj get, ?_,
    param, which, direct, typed.refs b found y t param h direct, kept,
    FrozenBorrow.EntryChain.of_kept (fun _ _ held =>
      Machine.start_root?_of_holds (c := i.code) held) kept⟩
  simp only [root, index, startRootTy]

/-- Each reference at the original entry is checked against the same
frozen declarations that supply the initial creation list. -/
theorem Received.selections {i : Input R} {d : Reading R} (e : i.Received d)
    {b : Body R.BodyTy} (found : (R.bodies i.src)[0]? = some b)
    {x : String} {t : R.BodyTy} {v : Held}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, v) ∈ i.start.args) :
    ∃ z, v.sel? = some z ∧ argSelection (R.cells i.src) (Machine.start i.code).store
      (HandleTypes.withFrozen (stackRootTy (R.bodies i.src) d.nodes [] (Machine.start i.code).store)
        (i.start.creations d.nodes.object)) b x t z = true := by
  obtain ⟨ct, ot, typed, _, _, objects⟩ := e.declarations
  rw [found] at typed
  obtain ⟨z, sel, placed⟩ := (e.args b found).selections x t param v arg
  exact ⟨z, sel, HandleOrigin.entry_selection i.base.entry.2.formed typed
    (EntryCreationTypes.canonical (nodes := d.nodes) objects)
    (fun _ _ held => Machine.start_root?_of_holds (c := i.code) held) param arg sel placed⟩

/-- A selection in a frozen object has its parameter's type under the
declaration of that object alone. -/
theorem Received.frozen_placed {i : Input R} {d : Reading R} (e : i.Received d)
    {b : Body R.BodyTy} (found : (R.bodies i.src)[0]? = some b)
    {x : String} {t : R.BodyTy} {v : Held} {z : Sel}
    (param : (x, t, BindMode.ref) ∈ b.params) (arg : (x, v) ∈ i.start.args)
    (sel : v.sel? = some z) (inside : z.inFrozen = true) :
    RowEdit.selectionPlaced (R.cells i.src) (Machine.start i.code).store (startFrozenTy d.nodes) t z = true := by
  obtain ⟨y, picked, placed⟩ := e.selections found param arg
  obtain rfl : y = z := Option.some.inj (picked.symm.trans sel)
  have whole : RowEdit.selectionPlaced (R.cells i.src) (Machine.start i.code).store
      (HandleTypes.withFrozen (stackRootTy (R.bodies i.src) d.nodes [] (Machine.start i.code).store)
        (i.start.creations d.nodes.object)) t y = true := by
    rcases Bool.or_eq_true_iff.mp placed with direct | word
    · exact Bool.or_eq_true_iff.mpr (.inl direct)
    · exact (Bool.and_eq_true_iff.mp word).2
  refine (RowEdit.selectionPlaced_root ?_).trans whole
  obtain ⟨o, root⟩ : ∃ o, y.storage.root = .frozen o := by
    change y.storage.root.isFrozen = true at inside
    cases eq : y.storage.root <;> simp [eq, Root.isFrozen] at inside
    exact ⟨_, rfl⟩
  have part : y.storage ∈ v.targets.getD [] ∨ y.storage ∈ v.support.places := by
    cases v with
    | owned => cases sel
    | ref => cases sel; exact .inl List.mem_cons_self
    | range => cases sel; exact .inr List.mem_cons_self
  have admits := i.base.entry.2.formed.refs (x, v) arg _ part
  rw [root] at admits
  obtain ⟨k, obj, rfl, get, kind⟩ := admits
  obtain ⟨_, _, _, _, _, objects⟩ := e.declarations
  have decl := objects k obj get
  rw [root]
  refine decl.trans (((HandleTypes.withFrozen_iff _ _ _ fun o u w left right => ?_).mpr
    (EntryStart.mem_creations.mpr ⟨k, obj, rfl, get, kind.symm, decl⟩)).symm)
  obtain ⟨i, a, rfl, geta, ka, ta⟩ := EntryStart.mem_creations.mp left
  obtain ⟨j, c, eq, getc, kc, tc⟩ := EntryStart.mem_creations.mp right
  obtain rfl := (Prod.mk.inj eq).2
  obtain rfl := Option.some.inj (geta.symm.trans getc)
  exact Prod.ext (ka.trans kc.symm) (Option.some.inj (ta.symm.trans tc))

theorem Received.entrySelections {i : Input R} {d : Reading R} (e : i.Received d) :
    EntrySelections d.witness i.src i.start i.base.entry.2.formed :=
  fun _ found _ _ _ param arg => e.selections found param arg

theorem Received.sitePlaces {i : Input R} {d : Reading R} (e : i.Received d)
    {placeTy : (R.setting i.src).Ty → Option R.BodyTy}
    (types : PlaceTypes (R.setting i.src) (R.cells i.src) (R.ownType i.src) placeTy (R.bodies i.src) d.nodes)
    (images : HandleTypes.FrozenImages (i.real d).run placeTy) :
    SitePlaces d.witness i.src i.env i.start i.base.entry.2.formed :=
  ⟨placeTy, types, fun _ _ _ _ _ _ _ _ _ => ⟨e.entrySelections, images⟩⟩

/-- Both consumers take the same root evidence for the actual arguments. -/
theorem Received.realized {i : Input R} {d : Reading R} (e : i.Received d)
    (formed : programFormed (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true) :
    EntryRealized i.code (R.cells i.src) (R.bodies i.src) d.nodes := by
  obtain ⟨ct, ot, typed, _, caller, _⟩ := e.declarations
  refine ⟨e.objects, e.domain, ?_, ?_, ?_, fun b found _ _ _ _ param arg sel inside =>
    e.frozen_placed found param arg sel inside⟩
  · exact fun x v mem => ⟨ct x, caller x v mem, startValue_fits (typed.caller x v mem).1⟩
  · exact fun x v mem => (typed.caller x v mem).2.1
  intro b found
  have a := e.args b found
  have safe : ∀ q ∈ writeEntryPlaces (Machine.start i.code).store b i.start.act,
      (∀ x, q.root ≠ .constant x) ∧ ∀ o, q.root ≠ .frozen o := by
    rcases e.writes b found with observed | direct
    · obtain ⟨sig, named, _, meets, readonly⟩ := i.base.entry.1
      have rows : rowsOnRefParams (R.bodies i.src) = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).2).1
      exact fun _ written => entry_writes_readonly (c := i.code) rows found a.names a.copies
        meets readonly (observed sig named) written
    · exact direct
  exact ⟨a.inputs, a.keys,
    fun q written => (safe q written).1, fun q written => (safe q written).2⟩

end Entry

/-- The very same entry supplies the count induction and the chapter
package. In particular the node map fixes both initial type tables. -/
structure Initial : Prop where
  program : programFormed (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true
  names : namesFormed (R.bodies i.src) = true
  entry : d.nodes (Code.entry i.code) = some (0, 0)
  received : i.Received d
  cells : LawfulCells (R.cells i.src)
  first : ∃ b, (R.bodies i.src)[0]? = some b ∧ 0 < b.nodes.length

/-- Both entry consumers use the same received argument list and typing.
The saved-copy comparison transfers the empty machine write list to the
original arguments. Thus no support-only observation has to count as a
write, and caller-retained objects need no restriction on their kind. -/
theorem processArrival {i : Input R} {d : Reading R} {b : Body R.BodyTy}
    {inputs : R.BodyTy} {ct : String → R.BodyTy} {ot : Nat → R.BodyTy}
    (program : programFormed (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true)
    (names : namesFormed (R.bodies i.src) = true)
    (found : (R.bodies i.src)[0]? = some b)
    (shape : EntryBindings.processParams inputs b.params)
    (modes : ∀ sig, R.entrySig i.src = some sig → EntryBindings.sameModes sig.params b.params)
    (typed : StartTyped (R.cells i.src) (R.bodies i.src)[0]?
      ((R.bodies i.src).constants (Code.consts (R.code i.src))) i.start ct ot) :
    startWrites b i.start = [] ∧
    ReceivedArgs (R.cells i.src) (Machine.start i.code).store
      (stackRootTy (R.bodies i.src) d.nodes [] (Machine.start i.code).store) b i.start.act i.start.args
      (LiveSupport (lentObjects (R.bodies i.src)[0]? i.start) (Machine.start i.code).store) := by
  obtain ⟨sig, named, received, _⟩ := i.base.entry.1
  have member := List.mem_of_getElem? found
  have plain : ∀ x t, (x, t, BindMode.own) ∈ b.params → machineName x = false := by
    intro x t param
    have mem : x ∈ (b.params ++ b.locals).map Prod.fst :=
      List.mem_map.mpr ⟨_, List.mem_append.mpr (.inl param), rfl⟩
    have all := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp names b member)).2
    simpa using List.all_eq_true.mp all x
      (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl mem))))
  have rows : rowsOnRefParams (R.bodies i.src) = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp program).2).1
  have first := typed
  rw [found] at first
  obtain ⟨empty, a⟩ := EntryBindings.arguments (c := i.code) (P := SourcePt)
    (stackRootTy (R.bodies i.src) d.nodes [] (Machine.start i.code).store)
    (LiveSupport (lentObjects (R.bodies i.src)[0]? i.start) (Machine.start i.code).store)
    first shape (modes sig named) received plain rows member
  have same := entry_writes_eq_start (P := SourcePt) (c := i.code) rows found a.names a.copies
  exact ⟨same.symm.trans empty, a.names, a.copies, a.selections, a.values, a.apart, a.keys⟩

/-- The two invocation forms need no independent argument or write
evidence. The caller and object declarations still use one joint typing. -/
theorem Initial.of_process {i : Input R} {d : Reading R} {b : Body R.BodyTy}
    {inputs : R.BodyTy} {ct : String → R.BodyTy} {ot : Nat → R.BodyTy}
    (program : programFormed (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true)
    (names : namesFormed (R.bodies i.src) = true)
    (entry : d.nodes (Code.entry i.code) = some (0, 0))
    (cells : LawfulCells (R.cells i.src))
    (found : (R.bodies i.src)[0]? = some b) (nonempty : 0 < b.nodes.length)
    (shape : EntryBindings.processParams inputs b.params)
    (modes : ∀ sig, R.entrySig i.src = some sig → EntryBindings.sameModes sig.params b.params)
    (domain : ∀ x t, d.nodes.caller x = some t → ∃ v, (x, v) ∈ i.start.caller)
    (typed : StartTyped (R.cells i.src) (R.bodies i.src)[0]?
      ((R.bodies i.src).constants (Code.consts (R.code i.src))) i.start ct ot)
    (meets : StatesMeet (σ := R.setting i.src) (R.ownType i.src)
      (R.history i.src (R.startOf i.src i.start).trace) (R.startOf i.src i.start).store i.start ot)
    (caller : ∀ x v, (x, v) ∈ i.start.caller → d.nodes.caller x = some (ct x))
    (objects : ∀ k x, i.start.objects[k]? = some x → d.nodes.object k = some (ot k)) :
    i.Initial d := by
  obtain ⟨empty, args⟩ := processArrival (i := i) (d := d) program names found shape modes typed
  refine ⟨program, names, entry, ⟨domain, ⟨ct, ot, typed, meets, caller, objects⟩, ?_, ?_⟩,
    cells, b, found, nonempty⟩
  · intro other eq
    obtain rfl := Option.some.inj (eq.symm.trans found)
    left
    intro sig named q written
    rw [empty] at written
    cases written
  · intro other eq
    obtain rfl := Option.some.inj (eq.symm.trans found)
    exact args

/-- Restrict the two total typing witnesses to the storage actually
present at invocation. The code points and all other readings are unchanged. -/
def withDeclarations (ct : String → R.BodyTy) (ot : Nat → R.BodyTy) : Reading R :=
  { d with nodes := { d.nodes with
      caller := fun x => if x ∈ i.start.caller.map Prod.fst then some (ct x) else none
      object := fun k => i.start.objects[k]?.map fun _ => ot k } }

/-- Fix one joint witness for all chapters of this execution. -/
noncomputable def startReading : Reading R :=
  i.withDeclarations d i.base.entry.2.typed.choose i.base.entry.2.typed.choose_spec.choose

/-- Choose the storage tables once, before using the reading for the
execution. The caller and object domains are exact even when no argument
refers to them. No uniqueness of the typing witnesses is needed. -/
theorem initialReading {i : Input R} {d : Reading R} {b : Body R.BodyTy}
    {inputs : R.BodyTy}
    (program : programFormed (R.cells i.src) (R.answers i.src) (R.bodies i.src) = true)
    (names : namesFormed (R.bodies i.src) = true)
    (entry : d.nodes (Code.entry i.code) = some (0, 0))
    (cells : LawfulCells (R.cells i.src))
    (found : (R.bodies i.src)[0]? = some b) (nonempty : 0 < b.nodes.length)
    (shape : EntryBindings.processParams inputs b.params)
    (modes : ∀ sig, R.entrySig i.src = some sig → EntryBindings.sameModes sig.params b.params) :
    ∃ ct ot,
      let read := i.startReading d
      StartTyped (R.cells i.src) (R.bodies i.src)[0]?
        ((R.bodies i.src).constants (Code.consts (R.code i.src))) i.start ct ot ∧
      StatesMeet (σ := R.setting i.src) (R.ownType i.src)
        (R.history i.src (R.startOf i.src i.start).trace) (R.startOf i.src i.start).store i.start ot ∧
      i.Initial read ∧
      (∀ x t, read.nodes.caller x = some t ↔ (∃ v, (x, v) ∈ i.start.caller) ∧ ct x = t) ∧
      (∀ k t, read.nodes.object k = some t ↔ (∃ o, i.start.objects[k]? = some o) ∧ ot k = t) := by
  let ct := i.base.entry.2.typed.choose
  let ot := i.base.entry.2.typed.choose_spec.choose
  obtain ⟨typed, meets⟩ := i.base.entry.2.typed.choose_spec.choose_spec
  let read := i.withDeclarations d ct ot
  have caller : ∀ x t, read.nodes.caller x = some t ↔
      (∃ v, (x, v) ∈ i.start.caller) ∧ ct x = t := by
    intro x t
    have present : x ∈ i.start.caller.map Prod.fst ↔ ∃ v, (x, v) ∈ i.start.caller := by
      constructor
      · intro mem
        obtain ⟨⟨y, v⟩, hv, eq⟩ := List.mem_map.mp mem
        change y = x at eq
        subst y
        exact ⟨v, hv⟩
      · rintro ⟨v, hv⟩
        exact List.mem_map.mpr ⟨(x, v), hv, rfl⟩
    rw [← present]
    change (if x ∈ i.start.caller.map Prod.fst then some (ct x) else none) = some t ↔ _
    by_cases mem : x ∈ i.start.caller.map Prod.fst <;> simp [mem]
  have objects : ∀ k t, read.nodes.object k = some t ↔
      (∃ o, i.start.objects[k]? = some o) ∧ ot k = t := by
    intro k t
    change (i.start.objects[k]?.map fun _ => ot k) = some t ↔ _
    cases i.start.objects[k]? <;> simp
  refine ⟨ct, ot, typed, meets, ?_, caller, objects⟩
  exact Initial.of_process (d := read) program names entry cells found nonempty shape modes
    (fun x t hit => ((caller x t).mp hit).1) typed meets
    (fun x v mem => (caller x _).mpr ⟨⟨v, mem⟩, rfl⟩)
    (fun k o hit => (objects k _).mpr ⟨⟨o, hit⟩, rfl⟩)

#print axioms initialReading

theorem Initial.initialCreations {i : Input R} {d : Reading R} (initial : i.Initial d)
    {b : Body R.BodyTy} (first : (R.bodies i.src)[0]? = some b)
    (modes : ∀ sig, R.entrySig i.src = some sig → EntryBindings.sameModes sig.params b.params)
    (safe : HandleOrigin.FrozenContents i.start)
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
  obtain ⟨sig, named, received, _⟩ := i.base.entry.1
  obtain ⟨ct, ot, typed, _, _, objects⟩ := initial.received.declarations
  rw [first] at typed
  have types : EntryCreationTypes i.start d.nodes ot (i.start.creations d.nodes.object) :=
    EntryCreationTypes.canonical objects
  have held := EntryBindings.handles flag (modes sig named) received i.base.entry.2.formed typed types
  exact ⟨(CreationHistory.of_run (i.real d) last).first, CreationTypesAt.start (c := i.code) types,
    HandleOrigin.initial_frozen (c := i.code) agree typed types held safe,
    (i.real d).creationLists last initial.cells agree typed types held safe rows⟩

open InOrder.Numbering

theorem Initial.checks {i : Input R} {d : Reading R} (h : i.Initial d)
    (sizes : Extra) (last : Event) : (InOrder.inOrder (i.real d) sizes last).EntryChecks :=
  ⟨⟨i.accepts.ownership, h.program, h.names⟩, h.entry,
    InOrder.entry_read (R := i.real d) (h.received.realized h.program), h.first⟩

/-- A reading follows exactly these machines in reverse chronological
order. Each incoming edge uses the same step source for the clock and
the simulation. -/
inductive Follows (i : Input R) (sizes : Extra) (taken : Event → StepSource → Event → Prop) :
    Event → Path → Prop where
  | start : Follows i sizes taken (Machine.start i.code) []
  | next {m u xs src} : Follows i sizes taken u xs → InOrder.Timed i.code i.env sizes u src m →
      taken u src m → Follows i sizes taken m (u :: xs)

theorem Follows.chain {i : Input R} {sizes taken m xs} (h : i.Follows sizes taken m xs) :
    SequentialArrivals.Chain taken (Machine.start i.code) m := by
  induction h with
  | start => exact .refl _
  | next _ _ edge ih => exact ih.tail edge

open InOrder in
theorem projectionReads (sizes : Extra) (m : Event) :
    SequentialArrivals.Reads (strand Point.own (stack d.nodes) (ofExtra sizes).number) m
      (InOrder.project (ofExtra sizes) d.nodes m) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, ?_⟩
  · intro x o
    change (mode Point.own x.mode).begun o = x.mode.begun o
    cases x.mode <;> rfl
  · intro k
    change (m.strands.map (strand Point.own (stack d.nodes) (ofExtra sizes).number)).any _ = _
    rw [List.any_map]
    refine congrArg (List.any m.strands) (funext fun x => ?_)
    have waits : (mode Point.own x.mode).joins k = x.mode.joins k := by cases x.mode <;> rfl
    change ((mode Point.own x.mode).joins k || (stack d.nodes x.frames).any fun g => g.children.contains k) =
      (x.mode.joins k || x.frames.any fun f => f.children.contains k)
    rw [waits, stack_children]

/-- Fix the run and projection by the witness. Only the numbering
and the step evidence for the supplied history remain to be produced. -/
def Simulation (m : Event) (xs : Path) : Prop :=
  ∃ (sizes : Extra) (V : SequentialArrivals.Reading (i.real d) (InOrder.inOrder (i.real d) sizes m)),
    V.view = InOrder.project (ofExtra sizes) d.nodes ∧
    V.strand = InOrder.strand InOrder.Point.own (InOrder.stack d.nodes) (ofExtra sizes).number ∧
    V.Goes = (InOrder.inOrder (i.real d) sizes m).Goes ∧
    i.Follows sizes V.Taken m xs ∧ V.StepLaws m ∧ V.KnownTo m

theorem Simulation.stands {i : Input R} {d : Reading R} {m xs}
    (sim : i.Simulation d m xs) (entry : i.Initial d) (limit : NoneTaken m) : HandlesCountedIn m ∧ m.statementsLive := by
  obtain ⟨sizes, V, view, strand, _, path, steps, known⟩ := sim
  have law : V.Lawful m := by
    refine ⟨steps, limit, InOrder.order_home_root m, path.chain, ?_, ?_⟩
    · rw [view]
      exact InOrder.project_start (ofExtra sizes) d.nodes i.code
    · intro u
      rw [strand, view]
      exact projectionReads d sizes u
  have here := SequentialArrivals.Reading.Stands.along law known path.chain
    (.initial law (entry.checks sizes m) entry.cells) (.refl m)
  exact ⟨here.counted law, here.live⟩

structure LocalSteps (read : Event → Store) : Prop where
  texts : ReaderTexts (R.code i.src).base.params (R.code i.src).base.source
  once : (R.typing i.src).SettlesAsRows (R.code i.src).base.params (R.code i.src).base.source
  laws : StateLaws (R.setting i.src)
  sound : DerivesSound (R.setting i.src) (R.derives i.src)
  reads : R.Reads i.src
  validity : ReadsTrace (R.setting i.src) (R.history i.src)
  types : TypesMatch (R.stateParams i.src) (R.cells i.src) (R.ownType i.src)
  simulate : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m → i.Past d read m → i.Simulation d m xs
  /-- `EdgeFacts` of each viewed machine of this one history, whose strict
  predecessors are described. #2327, which proves every input of the assembly,
  is to derive it. Where no group is launched, `EdgesSupported` (#2263) states
  only its `EdgeSupport`; `reads`, `joins` and `iterates` are `InvariantReads`,
  `JoinsEnter` and `IterationKeeps`. Where one is launched, `MemberEdgesGiven`
  (#2253) states all four. Neither statement fills this field as written: both
  take `RaceFreeRuns` of the whole run, which the assembly concludes. So each
  part is needed from the facts of this history alone. `incoming` cannot give
  the last three, since it takes `Seen`, which comes from this field. -/
  edges : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m → i.Past d read m → m.statementsLive →
    HandlesCountedIn m → Ordered m → (∀ ms, ms <:+ xs → R.DescribedAsSource i.src i.env i.start ms) → i.Edges m xs
  incoming : ∀ m xs, i.Past d read m → m.statementsLive → HandlesCountedIn m → Ordered m → i.Seen m xs →
    i.Plain m xs → DescribedSoFar (R := R) i.src i.env i.start i.base.entry.2.formed m xs →
    DescribeProof.LocalAt R i.src i.env i.start i.base.entry.2.formed m xs
  outgoing : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m → i.Past d read m → i.Plain m xs →
    R.Described i.src i.env i.start (m :: xs) → i.Coverage m xs → i.Answers d read m → i.Rows d m →
    CallsTake R i.src i.env i.start m xs
  viewed : ∀ m xs, i.Past d read m → m.statementsLive → HandlesCountedIn m → Ordered m → i.Seen m xs →
    ViewedSoFar (R := R) i.src i.env i.start i.base.entry.2.formed m xs →
    i.SelectedReads m xs → i.MemberArrival m xs
  arrival : ∀ ms n, RunTo i.code i.env ms n → NoneTaken (ms n) → i.OwnReads (ms n) →
    i.Past d read (ms n) → (ms n).statementsLive → Ordered (ms n) →
    i.Coverage (ms n) (prior ms n) → i.Arriving d ms n
  member : ∀ ms n, RunTo i.code i.env ms n → NoneTaken (ms n) → ¬ i.OwnReads (ms n) →
    i.Past d read (ms n) → (ms n).statementsLive → Ordered (ms n) →
    i.Coverage (ms n) (prior ms n) → i.SelectedReads (ms n) (prior ms n) → i.MemberTurn d read ms n
  row : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m → i.Past d read m → m.statementsLive →
    Ordered m → i.Coverage m xs → i.Answers d read m → i.Rows d m
  launch : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m →
    i.Done d read m xs → Ordered m → LaunchAt i.code i.env (R.judges i.src) (i.view d) m

structure Local (read : Event → Store) : Prop extends i.LocalSteps d read where
  initial : i.Initial d

variable {i d}

theorem Local.rules (h : i.Local d i.sourceStore) (basis : i.Basis d)
    (formed : SitesFormed (R.code i.src)) :
    OrderedRules i.code i.env (R.judges i.src) (i.view d) (i.Done d i.sourceStore) := by
  letI := R.bodyTypes i.src
  refine ⟨fun m xs ex none past => ((h.simulate m xs ex none past).stands h.initial none).1, ?_, h.launch⟩
  intro m xs ex none past count order
  have live := ((h.simulate m xs ex none past).stands h.initial none).2
  have earlier := DescribeProof.earlier_history (X := i.Done d i.sourceStore) ex
    (fun u v src reach edge path ys run => (past u v src reach edge path ys run).1)
  have before : ∀ ms, ms <:+ xs → R.DescribedAsSource i.src i.env i.start ms := by
    intro ms sub
    cases ms with
    | nil => exact True.intro
    | cons u ys => exact (earlier u ys sub).viewed
  have edges := h.edges m xs ex none past live count order before
  have rules : StateProof.MeasureRules R i.src := ⟨i.accepts, h.reads, h.laws⟩
  have seen : i.Seen m xs := by
    obtain ⟨_, each⟩ := edges
    exact StateProof.EdgeFacts.seenOn (Machine.asStatements (R.code i.src)) rules h.sound ex none each
  have plain : i.Plain m xs → R.Described i.src i.env i.start (m :: xs) := by
    intro calls
    have prev (u ys) (sub : u :: ys <:+ xs) := (earlier u ys sub).plain
      (fun z mem => calls z (List.mem_cons_of_mem _ (sub.subset mem)))
    have so : DescribedSoFar (R := R) i.src i.env i.start i.base.entry.2.formed m xs := by
      refine ⟨ex, none, fun n mem => (calls n mem).orLaunch, ?_⟩
      intro ms sub
      cases ms with
      | nil => exact True.intro
      | cons u ys => exact (prev u ys sub).1
    have known := DescribeProof.codeKnown_of_static runsCovered acceptedCodeFormed startedCallsPrecede
      i.accepts h.reads h.laws h.sound
    have facts : DescribeProof.ProgramFacts R i.src := ⟨known, i.accepts, h.reads, h.validity, h.types, formed⟩
    exact DescribeProof.prefix_description facts so (fun u ys sub => (prev u ys sub).2)
      (h.incoming m xs past live count order seen calls so) _ (List.suffix_refl _)
  have viewed : R.DescribedAsSource i.src i.env i.start (m :: xs) := by
    by_cases calls : i.Plain m xs
    · exact DescribeProof.asSource_calls calls (plain calls)
    have outside : ∃ n ∈ m :: xs, ¬ n.CallsOnly (R.code i.src) := by
      simpa only [Plain, Classical.not_forall, Classical.not_imp, exists_prop] using calls
    have part := h.viewed m xs past live count order seen ⟨ex, none, outside, before⟩ (i.selectedReads m xs)
    refine ⟨?_, part.objects⟩
    intro s f ready source
    by_cases launch : Reader.StepFrom m xs s (R.code i.src).launchesRun
    · exact part.launch s f ready source launch
    by_cases loop : Reader.StepFrom m xs s (R.code i.src).loopStep
    · exact part.loop s f ready source loop
    exact part.inner s f ready source launch loop
  have cov : i.Coverage m xs := by
    refine DescribeProof.property_in_view (R := R) (src := i.src) (start := i.start)
      (received := i.base.entry.2.formed) ex (Machine.asStatements (R.code i.src)) (Machine.asStatements_ids _)
      (fun pt a => ∃ st, stateAt (R.symbolic i.src) (R.derives i.src) (SPt.of pt) = some st ∧
        Covers (R.setting i.src) st a) ?_
    intro u ys sub s f ready source
    have here : R.DescribedAsSource i.src i.env i.start (u :: ys) := by
      rcases List.suffix_cons_iff.mp sub with eq | shorter
      · rw [eq]
        exact viewed
      · exact before _ shorter
    obtain ⟨inputs, walk, _⟩ := here.1 s f ready source
    obtain ⟨st, v, state, _, covers, _⟩ := runsCovered R i.src i.accepts h.reads h.laws h.sound _ _ inputs
      (DescribeProof.traced_run walk.traced)
    exact ⟨st, state, v, covers⟩
  have turns : i.OwnReads m → ∀ ms n, RunTo i.code i.env ms n → ms n = m → prior ms n = xs →
      i.AtTurn d ms n := by
    intro own ms n run last history
    subst m
    subst xs
    refine CallProof.callsStep basis run none ?_ (h.arrival ms n run none own past live order cov)
    intro q lt
    obtain ⟨src, edge⟩ := run.2 q lt
    have earlier := run.before (Nat.le_of_lt lt)
    have path := run.reaches lt (Nat.le_refl n)
    have prev := (past _ _ src (run.started (Nat.le_of_lt lt)) edge path _ (actual earlier)).1
    exact prev.turns (fun z through => own z ⟨through.1, through.2.trans (.step _ _ _ src edge path)⟩)
      ms q earlier rfl rfl
  have members : ¬ i.OwnReads m → ∀ ms n, RunTo i.code i.env ms n → ms n = m → prior ms n = xs →
      i.MemberTurn d i.sourceStore ms n := by
    intro other ms n run last history
    subst m
    subst xs
    exact h.member ms n run none other past live order cov (i.selectedReads _ _)
  have answers : i.Answers d i.sourceStore m := by
    constructor
    · intro own
      obtain ⟨ms, run, last, history⟩ := indexed ex
      have proved := (turns own ms _ run last history).proves
      rw [last] at proved
      intro s st f fn j running point v keys q yes
      rw [own m ⟨running.1, .refl _⟩ s st f running]
      exact proved s st f fn j running point v keys q yes
    · intro own diff s st f k j running
      exact (diff (DescribeProof.MemberStacks.storeAtOwnReads (b := i.code) (ty := R.typing i.src)
        i.accepts.contexts formed h.texts h.once running.1 none running.2.1 own)).elim
    intro own
    obtain ⟨ms, run, last, history⟩ := indexed ex
    subst m
    exact (members own ms _ run rfl history).answers basis run none
  have rows := h.row m xs ex none past live order cov answers
  exact ⟨viewed, fun calls => ⟨plain calls, h.outgoing m xs ex none past calls (plain calls) cov answers rows⟩,
    live, edges, cov, answers, rows, members, turns⟩

/-- Projection for #2327. The next step may take the first permission. -/
theorem Local.reached (h : i.Local d i.sourceStore) (basis : i.Basis d)
    (sites : OrderedSites i.code i.env (R.judges i.src) (i.view d) (i.Done d i.sourceStore))
    (m : Event) (reach : Reaches i.code i.env (Machine.start i.code) m) (none : NoneTaken m) :
    Histories i.code i.env (i.Done d i.sourceStore) m ∧ Finished i.code i.env (R.judges i.src) (i.view d) m := by
  obtain ⟨xs, ex⟩ := execution_of_reaches reach
  have get := fun ys (run : Execution i.code i.env (m :: ys)) =>
    orderedHistory sites (h.rules basis sites.formed) run none
  exact ⟨fun ys run => (get ys run).1, (get xs ex).2⟩

end Input
end Kernel.SafetyAssembly
