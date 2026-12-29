import Whitefoot.SafetyProof.History
import Whitefoot.SafetyProof.CallPrefix
import Whitefoot.SafetyProof.Composition
import Whitefoot.OwnProofs.MemberConclusions
import Whitefoot.MemberSteps

/-! # The ordered part of the safety construction

The running-row condition is separated into the points it preserves and
the two ways to read a row. In particular the empty member return need
not have a node. -/

namespace Kernel.SafetyAssembly
open PrefixInduction ReadyArrivalsProof

section Rows
variable {C P T : Type} [Code C P] [PointReading P] [DecidableEq T]

structure RowEvidence (c : C) (env : Env) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool)
    (prog : OwnProgram T) (nodes : NodeMap P T) (val : Machine P → Frame P → Valuation) (m : Machine P) : Prop where
  points : ∀ s st f, RunningFrame c env m s st f →
    PointsStay f (execRow st.reach (Code.rowAt c f.point f.act) m.store [])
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
  · exact fun h s st f rest run stack => ⟨h.points s st f run, h.control s st f rest run stack⟩
  · intro rows
    refine ⟨?_, fun s st f rest run stack => (rows s st f rest run stack).2⟩
    intro s st f run
    obtain ⟨rest, stack⟩ := run.2.2.2.2.2
    exact (rows s st f rest run stack).1
end Rows

/-- Choices shared by the chapters at one accepted input. The code layout,
operands, views at launches and targets come from the same projections. -/
structure Reading (R : Reader) where
  nodes : NodeMap SourcePt R.BodyTy
  views : ViewMap
  inMember : SourcePt → Option String
  memberEnd : SourcePt → Option String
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
  ⟨d.nodes, d.views, d.inMember, d.memberEnd, d.ownVal, d.callVal, d.targets, d.variant,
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
abbrev Rows (m : Event) :=
  RowEvidence i.code i.env (R.cells i.src) (R.answers i.src) (R.bodies i.src) d.nodes d.ownVal m
abbrev Answers (m : Event) :=
  ProvesHoldsAt i.code i.env (R.cells i.src) (R.answers i.src) d.nodes d.ownVal m
abbrev Description (m : Event) (xs : Path) :=
  ArrivalsDescribedIn (R.setting i.src) (R.symbolic i.src) (R.derives i.src) (R.history i.src)
    (R.symbolic i.src).joinOf (R.symbolic i.src).preds (R.symbolic i.src).opens referentBinding SPt.of
    (R.InSource i.src) ((m :: xs).map (Machine.asStatements (R.code i.src)))
abbrev Coverage (m : Event) (xs : Path) :=
  ArrivalsCoveredIn (R.setting i.src) (R.symbolic i.src) (R.derives i.src) (R.history i.src)
    (R.symbolic i.src).joinOf (R.symbolic i.src).preds (R.symbolic i.src).opens referentBinding SPt.of
    (R.InSource i.src) ((m :: xs).map (Machine.asStatements (R.code i.src)))

/-- This is a case distinction inside the induction. When some frame
reads its starter's activation we need the member version from #2253. -/
def OwnReads (m : Event) : Prop :=
  ∀ u, PassesThrough i.code i.env m u → ∀ s st f, RunningFrame i.code i.env u s st f → f.readAct = f.act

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

/-- Ordered members read the launcher's bindings. These are the local
inputs for #2253, including the suffix after a member has returned. -/
structure MemberTurn (ms : Nat → Event) (n : Nat) : Prop where
  state : ∀ s st f k j, RunningFrame i.code i.env (ms n) s st f → d.nodes f.point = some (k, j) →
    ∀ v, KeyVals (d.ownVal (ms n) f) v → ∀ q, q.isApart = false → R.answers i.src k j q = true →
      q.holds (R.cells i.src) v (ms n).store f.readAct = true
  apart : letI := R.bodyTypes i.src;
    ∀ s st f fn j b, RunningFrame i.code i.env (ms n) s st f →
      (i.calls d).site f.point = some (fn, j) → (R.functions i.src).fn? fn = some b →
      ∀ v, KeyVals (d.callVal (ms n) f) v →
        RowApartOn (ParamKept (ms n) b.boundary) b.boundary (R.nodeStates i.src fn j) v (ms n).store f.readAct
  paths : letI := R.bodyTypes i.src;
    CallProof.PathsKept (R.functions i.src) i.code (i.calls d) i.env d.entry ms n
  selected : letI := R.bodyTypes i.src;
    ArgumentsStillSelectAt i.code i.env (R.functions i.src) (i.calls d) d.entry ms n
  judged : letI := R.bodyTypes i.src;
    CallsJudgedTrulyAt i.code i.env (R.functions i.src) (i.calls d) (ms n)
  ranges : letI := R.bodyTypes i.src;
    RowRangesApartHoldsAt i.code i.env (R.functions i.src) (i.calls d) (ms n)
  own : OwnEntriesApartHoldsAt i.code i.env (R.functions i.src) (i.calls d) (ms n)

theorem MemberTurn.kept {i : Input R} {d : Reading R} {ms n} (h : i.MemberTurn d ms n) :
    letI := R.bodyTypes i.src
    KeptRowApartAt i.code i.env (R.functions i.src) (i.calls d) (ms n) :=
  fun s st f fn j b run site body => h.apart s st f fn j b run site body _ (KeyVals.refl _)

theorem MemberTurn.answers {i : Input R} {d : Reading R} {ms n} (h : i.MemberTurn d ms n)
    (B : i.Basis d) (run : RunTo i.code i.env ms n) (none : NoneTaken (ms n)) : i.Answers d (ms n) := by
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

structure Done (m : Event) (xs : Path) : Prop where
  live : m.statementsLive
  describes : i.Description m xs
  covered : i.Coverage m xs
  answers : i.Answers d m
  rows : i.Rows d m
  members : ¬ i.OwnReads m → ∀ ms n, RunTo i.code i.env ms n → ms n = m → prior ms n = xs → i.MemberTurn d ms n
  turns : i.OwnReads m → ∀ ms n, RunTo i.code i.env ms n → ms n = m → prior ms n = xs → i.AtTurn d ms n

abbrev Past (m : Event) :=
  Before i.code i.env (Histories i.code i.env (fun u ys =>
    i.Done d u ys ∧ Prior i.code i.env (R.judges i.src) (i.view d) u)) m

abbrev Simulation (m : Event) :=
  SequentialArrivals.Supplied (InOrder.Program (Started SiteCode)) (InOrder.Point SourcePt) (i.real d) m

structure Local : Prop where
  laws : StateLaws (R.setting i.src)
  sound : DerivesSound (R.setting i.src) (R.derives i.src)
  ordered : SymCode.Ordered (R.symbolic i.src)
  simulate : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m → i.Past d m → i.Simulation d m
  describe : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m → i.Past d m →
    m.statementsLive → HandlesCountedIn m → Ordered m → i.Description m xs
  arrival : ∀ ms n, RunTo i.code i.env ms n → NoneTaken (ms n) → i.OwnReads (ms n) →
    i.Past d (ms n) → (ms n).statementsLive → Ordered (ms n) →
    i.Coverage (ms n) (prior ms n) → i.Arriving d ms n
  member : ∀ ms n, RunTo i.code i.env ms n → NoneTaken (ms n) → ¬ i.OwnReads (ms n) →
    i.Past d (ms n) → (ms n).statementsLive → Ordered (ms n) →
    i.Coverage (ms n) (prior ms n) → i.SelectedReads (ms n) (prior ms n) → i.MemberTurn d ms n
  row : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m → i.Past d m → m.statementsLive →
    Ordered m → i.Coverage m xs → i.Answers d m → i.Rows d m
  launch : ∀ m xs, Execution i.code i.env (m :: xs) → NoneTaken m →
    i.Done d m xs → Ordered m → LaunchAt i.code i.env (R.judges i.src) (i.view d) m

variable {i d}

theorem Local.rules (h : i.Local d) (basis : i.Basis d) (covered : StepStaysCovered) :
    OrderedRules i.code i.env (R.judges i.src) (i.view d) (i.Done d) := by
  letI := R.bodyTypes i.src
  refine ⟨fun m xs ex none past => (h.simulate m xs ex none past).counted, ?_, h.launch⟩
  intro m xs ex none past count order
  obtain ⟨S, V, law, checks, cells, known⟩ := h.simulate m xs ex none past
  have live := (SequentialArrivals.Reading.Stands.along law known law.history
    (.initial law checks cells) (.refl m)).live
  have desc := h.describe m xs ex none past live count order
  have cov : i.Coverage m xs :=
    describedRunsCovered (R.setting i.src) (R.symbolic i.src) (R.derives i.src) (R.history i.src)
      (R.symbolic i.src).joinOf (R.symbolic i.src).preds (R.symbolic i.src).opens referentBinding SPt.of
      (R.InSource i.src) covered h.laws h.sound i.accepts.headers
      (codeFormed_of h.ordered i.accepts.complete.2.2.2) _ desc
  have turns : i.OwnReads m → ∀ ms n, RunTo i.code i.env ms n → ms n = m → prior ms n = xs →
      i.AtTurn d ms n := by
    intro own ms n run last history
    subst m
    subst xs
    have before : Before i.code i.env (fun u => ∀ seq j, RunTo i.code i.env seq j → seq j = u →
        i.AtTurn d seq j) (ms n) := by
      intro u v s reach edge path seq j earlier eq
      subst u
      have prev := (past _ v s reach edge path _ (actual earlier)).1
      exact prev.turns (fun z through => own z ⟨through.1, through.2.trans (.step _ _ _ s edge path)⟩)
        seq j earlier rfl rfl
    obtain ⟨old, facts⟩ := CallProof.earlier run before
    exact CallProof.callsStep basis run none old facts (h.arrival ms n run none own past live order cov)
  have members : ¬ i.OwnReads m → ∀ ms n, RunTo i.code i.env ms n → ms n = m → prior ms n = xs →
      i.MemberTurn d ms n := by
    intro other ms n run last history
    subst m
    subst xs
    exact h.member ms n run none other past live order cov (i.selectedReads _ _)
  have answers : i.Answers d m := by
    by_cases own : i.OwnReads m
    · obtain ⟨ms, run, last, history⟩ := indexed ex
      have proved := (turns own ms _ run last history).proves
      rw [last] at proved
      intro s st f fn j running point v keys q yes
      rw [own m ⟨running.1, .refl _⟩ s st f running]
      exact proved s st f fn j running point v keys q yes
    obtain ⟨ms, run, last, history⟩ := indexed ex
    subst m
    exact (members own ms _ run rfl history).answers basis run none
  exact ⟨live, desc, cov, answers, h.row m xs ex none past live order cov answers, members, turns⟩

/-- Projection for #2327. The next step may take the first permission. -/
theorem Local.reached (h : i.Local d) (basis : i.Basis d) (covered : StepStaysCovered)
    (sites : OrderedSites i.code i.env (R.judges i.src) (i.view d) (i.Done d))
    (m : Event) (reach : Reaches i.code i.env (Machine.start i.code) m) (none : NoneTaken m) :
    Histories i.code i.env (i.Done d) m ∧ Finished i.code i.env (R.judges i.src) (i.view d) m := by
  obtain ⟨xs, ex⟩ := execution_of_reaches reach
  have get := fun ys (run : Execution i.code i.env (m :: ys)) =>
    orderedHistory sites (h.rules basis covered) run none
  exact ⟨fun ys run => (get ys run).1, (get xs ex).2⟩

end Input
end Kernel.SafetyAssembly
