module

public import Whitefoot.CallProof.Kept
public import Whitefoot.CallProof.Arguments
public import Whitefoot.CallProof.KeyAnswers
public import Whitefoot.LaunchFrames
public import Whitefoot.SafetyProof.SelectedPrefix

/-!
# One turn of an execution, for the calls [EFF-5, REF-1, OWN-7]

`callsStep` is the part about calls of the joint induction over an execution's
prefixes. At each turn it takes what the arrival there gives (`CallArrival`)
and what was concluded before (`CallsAt`), and concludes, in this order:

1. the paths passed for each activation in use still select what was passed
   (`PathsKept`), from the same sequence's previous turn;
2. the row's answers are true of ordinary places, of ranges cut short and of
   one parameter's entries (`RowsAt`);
3. every answer of the running nodes holds, under every reading of a loop's key
   sets (`ProvesHoldsAt`);
4. the judgments of a call and of a launch made there stand on true answers
   (`CallsJudgedTrulyAt`, `LaunchesJudgedTrulyAt`).

The second takes the fourth only at earlier turns of this sequence.
A call's positions and judgments use the valuation at the turn of the
call, even when several schedules reach the same later machine.
A turn at which no permission was taken may be about
to take the first one. What holds after that is #2118's.

Each turn's facts are of frames read in their own activations
(`PointReading.own`), as the paths, the rows and the call judgments are.
-/

@[expose] public section


namespace Kernel
attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct
namespace CallProof

open PrefixInduction ReadyArrivalsProof

variable {T K C P Q : Type}
variable [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] {prog : Prog T K} {c : C} {r : Realization T P}
  {env : Env} {e : EntryCall T} {ms : Nat → Machine P} {n : Nat} {J : Judges Q} {R : RunReading P Q T}
  {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool} {vm : ViewMap} {nodeOf : P → Option (Nat × Nat)}
  {val : Machine P → Frame P → Valuation}

/-- Invocation creates its values without reading a source place. There
are no caller paths to resolve or assumptions to use for disjointness. -/
def processCall (name : String) (b : Boundary T K) (cells : TypeCells T) : EntryCall T where
  site := { callee := name, args := selfArgs b }
  state := ⟨cells, fun _ => false, fun _ => none, []⟩
  val := fun _ => 0
  act := ([], 0)
  passed := fun x => ⟨.binding x, []⟩

private theorem processStore (args : ∀ x h, (x, h) ∈ (Code.entryStart (P := P) c).args →
    h.targets = none) (a : ActId) :
    let s := (Machine.start c : Machine P).store
    heldWellFormed (s.recall s a) a = true := by
  let s := (Machine.start c : Machine P).store
  have values : ∀ e ∈ (s.recall s a).roots, ∃ v, e.2 = Held.owned v := by
    rintro ⟨root, h⟩ mem
    have here : (root, h) ∈ s.roots := by
      rcases List.mem_append.mp mem with left | right
      · exact (List.mem_filter.mp left).1
      · exact (List.mem_filter.mp right).1
    rcases Machine.start_root_mem here with source | ⟨_, v, _, _, eq⟩
    · cases source with
      | caller _ => exact ⟨_, rfl⟩
      | object _ => exact ⟨_, rfl⟩
      | arg arg =>
        have noRef := args _ _ arg
        cases h <;> first | exact ⟨_, rfl⟩ | cases noRef
    · exact ⟨v, eq⟩
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    rintro ⟨root, h⟩ mem
    obtain ⟨v, eq⟩ := values _ mem
    change h = .owned v at eq
    subst h
    cases root <;> simp [passedOutside, Held.targets, Held.support, RefSupport.places, Held.base, Held.selectors]
  · apply List.all_eq_true.mpr
    rintro ⟨root, h⟩ mem
    obtain ⟨v, eq⟩ := values _ mem
    change h = .owned v at eq
    subst h
    rfl

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
private theorem processActual {b : Boundary T K}
    (owned : ∀ p ∈ b.params, p.mode = .owned) (i : Nat) :
    (selfArgs b)[i]? = none ∨ ∃ x, (selfArgs b)[i]? = some (.byValue false none [] x) := by
  unfold selfArgs
  rw [List.getElem?_map]
  cases h : b.params[i]? with
  | none => exact .inl rfl
  | some p => exact .inr ⟨p.name, by simp [owned p (List.mem_of_getElem? h)]⟩

omit [DecidableEq T] in
theorem processFootprint {b : Boundary T K}
    (owned : ∀ p ∈ b.params, p.mode = .owned) (entry : Bool) :
    footprintAt entry b (selfArgs b) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro rd _
  split
  · rfl
  · rename_i i _
    rcases processActual owned i with miss | ⟨x, hit⟩
    · rw [miss]
    · rw [hit]

/-- Apply the ordinary EFF-5 and path judgments at the selected node.
The node witness fixes the callee and the table used at that point. -/
theorem process_at {name : String} {j : Nat} {f : Fn T K} {b : BodyView T}
    (_node : AtNode prog r (Code.entry c : P) name j f b)
    (owned : ∀ p ∈ f.boundary.params, p.mode = .owned)
    (row : f.boundary.row = [])
    (args : ∀ x h, (x, h) ∈ (Code.entryStart (P := P) c).args → h.targets = none) :
    (processCall name f.boundary (r.states name j).tc).Made f.boundary (r.states name j)
      (r.val (Machine.start c) (startFrame c)) (Machine.start c : Machine P).store
      (startFrame (P := P) c).act := by
  have covers : comparedCovers f.boundary = [] := by
    simp [comparedCovers, Boundary.rowCovers, row, selfFootprint, processFootprint owned]
  have values : byValueEffects (selfArgs f.boundary) = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro i _
    rcases processActual owned i with miss | ⟨x, hit⟩
    · rw [miss]
    · simp [hit]
  refine {
    judged := ?_
    answers := fun _ yes => by cases (show false = true from yes)
    chosen := ?_
    selects := ⟨processStore args _, fun _ _ _ _ mem => by simp [covers] at mem⟩
    owned := fun x => .inl ⟨x, rfl⟩
    unopened := rfl
    plain := fun _ _ h => by cases h
    cells := rfl
    rooted := fun _ _ h => by cases h
    steps := fun _ _ _ _ _ _ _ mem => by simp [covers] at mem }
  · simp only [eff5Check, processCall, callAccesses, Boundary.substRow, row,
      List.flatMap_nil, List.nil_append, values, footprint, processFootprint owned]
    rfl
  · intro x paths eq
    change f.boundary.argument (selfArgs f.boundary) x = some (.ref paths) at eq
    unfold Boundary.argument at eq
    cases h : f.boundary.params.findIdx? (·.name == x) with
    | none => simp [h] at eq
    | some i =>
      rcases processActual owned i with miss | ⟨y, hit⟩
      · simp [h, miss] at eq
      · simp [h, hit] at eq

/-- The point lookup fixes the function and node for every witness
of the entry call, even when the control graph has leading vertices. -/
theorem process_made {name : String} {j : Nat} {f : Fn T K} {b : BodyView T}
    (node : AtNode prog r (Code.entry c : P) name j f b)
    (owned : ∀ p ∈ f.boundary.params, p.mode = .owned)
    (row : f.boundary.row = [])
    (args : ∀ x h, (x, h) ∈ (Code.entryStart (P := P) c).args → h.targets = none) :
    EntryCallMade c prog r (processCall name f.boundary (r.states name j).tc) := by
  intro other g view index atNode
  obtain ⟨same, point⟩ := Prod.mk.inj (Option.some.inj (atNode.site.symm.trans node.site))
  subst other j
  have fnEq := Option.some.inj (atNode.fn.symm.trans node.fn)
  subst g
  exact process_at atNode owned row args

#print axioms process_at

/-- What the program, its code and its reading give before any execution. -/
structure CallBasis (prog : Prog T K) (c : C) (r : Realization T P) (e : EntryCall T) (tc : TypeCells T)
    (pr : Nat → Nat → Query T → Bool) (vm : ViewMap) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) : Prop where
  laid : Laid prog c r
  consts : ConstArgsUnwritten prog
  paths : PathsResolveByStep prog r
  cells : ∀ fn i, LawfulCells (r.states fn i).tc
  written : ∀ f ∈ prog, f.boundary.NamesNoSummary
  values : StartArgsAreValues (P := P) c
  made : EntryCallMade c prog r e
  opens : OpensOnlyWhereWaiting prog r
  unkeyed : CoversUnkeyed prog r
  alike : NodesAlike tc pr prog r vm nodeOf val

/-- A statement-run consumer retains the three view obligations. A call
consumer up to the first permission uses none of them, even if another
strand is poised to launch a counted loop. -/
abbrev StatementInput (runs : Bool) (p : Prop) : Prop := if runs then p else True

/-- What turn `n` of an execution owes to the other parts on arrival. A field
about a pair of turns, or about how an activation began, speaks of this
sequence. `changes` is of the step that arrives. `permitted` is the condition on
the implementation's choice (`PermittedChoice`) at a launch about to be made. -/
structure SeparationInputs (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (ms : Nat → Machine P) (n : Nat)
    (paths : Nat → Prop) (comparisons : Prop) (runs : Bool := true) : Prop where
  rows : RowsStayLocalIn c env (ms n)
  refs : ReferencesKept c env prog r ms n
  passed : ∀ j, n = j + 1 → paths j
  states : PassedStatesHeldAt c env r ms n
  opened : OpenedStatesApartAt c env r (ms n)
  changes : ∀ q, n = q + 1 → StorageChangesNamedAt c env prog r e ms q
  formed : FramesHoldReferencesAt (ms n)
  positions : comparisons
  viewed : StatementInput runs (RunsViewedAt c env prog r R (ms n))
  separates : StatementInput runs (∀ s st g members cells next, RunningFrame c env (ms n) s st g →
    AtSite c (ms n) st g members cells next → env.overlap g.origin ((ms n).counts g.origin).sites = true →
    R.SeparatesAt J g.point)
  permitted : StatementInput runs (∀ st g members cells next, AtSite c (ms n) st g members cells next →
    env.overlap g.origin ((ms n).counts g.origin).sites = true → (R.views g.point).permits J = true)

structure CallInputs (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (ms : Nat → Machine P) (n : Nat)
    (paths : Nat → Prop) (comparisons : Prop) (runs : Bool := true) : Prop extends
    SeparationInputs prog c r J R env e ms n paths comparisons runs where
  answers : StateAnswersAt c env tc pr nodeOf val (ms n)

abbrev IncomingCalls (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T)
    (env : Env) (e : EntryCall T) (ms : Nat → Machine P) (n : Nat) (runs : Bool := true) : Prop :=
  SeparationInputs prog c r J R env e ms n (PassedOn c env prog r ms) (PositionsOn c env prog r ms n) runs

abbrev CallArrival (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (ms : Nat → Machine P) (n : Nat) (runs : Bool := true) : Prop :=
  CallInputs prog c r J R env e tc pr nodeOf val ms n (PassedOn c env prog r ms) (PositionsOn c env prog r ms n) runs

/-- Only the selected strand supplies paths and positions at a beginning. -/
abbrev SelectedIncoming (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (ms : Nat → Machine P) (n : Nat)
    (sources : Nat → StepSource) (runs : Bool := true) : Prop :=
  SeparationInputs prog c r J R env e ms n
    (PassedOnSelected c env prog r ms sources)
    (CoverPositionsBy c env prog r (ms n) fun u s v =>
      ∃ j < n, u = ms j ∧ v = ms (j + 1) ∧ sources j = .strand s) runs

abbrev SelectedCallArrival (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (ms : Nat → Machine P) (n : Nat)
    (sources : Nat → StepSource) (runs : Bool := true) : Prop :=
  CallInputs prog c r J R env e tc pr nodeOf val ms n
    (PassedOnSelected c env prog r ms sources)
    (CoverPositionsBy c env prog r (ms n) fun u s v =>
      ∃ j < n, u = ms j ∧ v = ms (j + 1) ∧ sources j = .strand s) runs

/-- What is concluded of the calls at turn `n`, with what the arrival gave. -/
structure CallsAt (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (ms : Nat → Machine P) (n : Nat) (runs : Bool := true) : Prop where
  arrival : CallArrival prog c r J R env e tc pr nodeOf val ms n runs
  paths : PathsKept prog c r env e ms n
  writes : CheckedRoutes prog c r env e ms n →
    ∀ {s st fr fn i f b site callee}, RunningFrame c env (ms n) s st fr →
      AtNode prog r fr.point fn i f b → (b.node i).callSite? = some site →
      boundaryOf prog site.callee = some callee → CallWrites r (ms n) fr fn i site callee
  keptRows : KeptRowApartAt c env prog r (ms n)
  selected : ArgumentsStillSelectAt c env prog r e ms n
  rows : RowsAt c env prog r (ms n)
  ordinary : AnswersHoldAt c env r (ms n)
  proves : ProvesHoldsAt c env tc pr nodeOf val (ms n)
  judged : CallsJudgedTrulyAt c env prog r (ms n)
  launches : LaunchesJudgedTrulyAt c env prog r J R (ms n)

variable {runs : Bool}

/-- The premises of the path, row and range conclusions at turn `n`, from the
arrivals of the sequence up to it, and the call judgments of its earlier turns. -/
theorem given_of (B : CallBasis prog c r e tc pr vm nodeOf val) (run : RunTo c env ms n) (ordered : NoneTaken (ms n))
    (before : ∀ q, q < n → CallsAt prog c r J R env e tc pr nodeOf val ms q runs)
    (A : IncomingCalls prog c r J R env e ms n runs) : Given prog c r J R env e ms n := by
  have upto : ∀ q, q ≤ n → IncomingCalls prog c r J R env e ms q runs := by
    intro q le
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact (before q lt).arrival.toSeparationInputs
    · exact A
  exact {
    laid := B.laid
    consts := B.consts
    paths := B.paths
    cells := B.cells
    written := B.written
    values := B.values
    made := B.made
    run := run
    rows := A.rows
    refs := A.refs
    launched := fun taken => (taken ordered).elim
    runs := fun taken => (taken ordered).elim
    passed := fun j lt => (upto (j + 1) lt).passed j rfl
    states := fun q le => (upto q le).states
    changes := fun q lt => (upto (q + 1) lt).changes q rfl
    formed := fun q le => (upto q le).formed
    nodes := fun q le =>
      let here := upto q le
      ⟨here.positions, missOpened here.states, here.opened⟩
    answers := fun q lt => (before q lt).judged
    names := .own }

/-- Separation precedes the destination's state answers. Only earlier
judgments are available when constructing this stage. -/
structure SeparatedAt (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T)
    (env : Env) (e : EntryCall T) (ms : Nat → Machine P) (n : Nat) (runs : Bool := true) : Prop where
  inputs : IncomingCalls prog c r J R env e ms n runs
  ordered : NoneTaken (ms n)
  paths : PathsKept prog c r env e ms n
  setting : Setting prog c r env e ms n
  rows : RowsAt c env prog r (ms n)

theorem separateStep (B : CallBasis prog c r e tc pr vm nodeOf val) (run : RunTo c env ms n) (ordered : NoneTaken (ms n))
    (before : ∀ q, q < n → CallsAt prog c r J R env e tc pr nodeOf val ms q runs)
    (A : IncomingCalls prog c r J R env e ms n runs) :
    SeparatedAt prog c r J R env e ms n runs := by
  have G := given_of B run ordered before A
  have paths : PathsKept prog c r env e ms n := by
    cases n with
    | zero => exact G.kept
    | succ k => exact G.step (before k (Nat.lt_succ_self k)).paths
  have H := G.setting paths
  exact ⟨A, ordered, paths, H, G.rowsAt H.passed ordered⟩

theorem SeparatedAt.finish (h : SeparatedAt prog c r J R env e ms n runs)
    (B : CallBasis prog c r e tc pr vm nodeOf val) (state : StateAnswersAt c env tc pr nodeOf val (ms n)) :
    CallsAt prog c r J R env e tc pr nodeOf val ms n runs := by
  have H := h.setting
  have answers := ordinaryAnswers H B.alike state
  exact {
    arrival := ⟨h.inputs, state⟩
    paths := h.paths
    writes := fun checked => H.callWrites checked
    keptRows := H.rows
    selected := H.passed
    rows := h.rows
    ordinary := answers
    proves := everyAnswer H B.unkeyed h.ordered B.alike state
    judged := callsJudgedTruly answers
    launches := launchesJudgedTruly answers fun _ _ _ _ _ _ _ _ => rfl }

/-- One turn of an execution. The first turn has no earlier one, and takes the
entry's paths from the call that starts the execution (`Given.kept`). -/
theorem callsStep (B : CallBasis prog c r e tc pr vm nodeOf val) (run : RunTo c env ms n) (ordered : NoneTaken (ms n))
    (before : ∀ q, q < n → CallsAt prog c r J R env e tc pr nodeOf val ms q runs)
    (A : CallArrival prog c r J R env e tc pr nodeOf val ms n runs) :
    CallsAt prog c r J R env e tc pr nodeOf val ms n runs :=
  (separateStep B run ordered before A.toSeparationInputs).finish B A.answers

/-- Close the call induction on this prefix. Later turns may use earlier
judgments, including the actual step at which an activation began. -/
theorem callsOnPrefixes (B : CallBasis prog c r e tc pr vm nodeOf val)
    {sources : Nat → StepSource} (path : SelectedPrefix c env ms sources n) (ordered : NoneTaken (ms n))
    (arrive : ∀ j, j ≤ n → (∀ q, q < j → CallsAt prog c r J R env e tc pr nodeOf val ms q runs) →
      CallArrival prog c r J R env e tc pr nodeOf val ms j runs) :
    ∀ j, j ≤ n → CallsAt prog c r J R env e tc pr nodeOf val ms j runs := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro le
    have before := fun q (lt : q < j) => ih q lt (Nat.le_trans (Nat.le_of_lt lt) le)
    exact callsStep B (path.cut le).run
      (fun y hy => ordered y (members_of_reaches (path.cut le).reaches (path.run.reaches le (Nat.le_refl _)) hy))
      before (arrive j le before)

/-- A newly framed activation identifies the selected source, even when
we only have a beginning for the pair of machines. -/
theorem beginningSource {sources : Nat → StepSource} (path : SelectedPrefix c env ms sources n)
    {j : Nat} (lt : j < n) {s : StrandId} {st : Strand P} {g : Frame P} {act : ActId}
    (b : BeginsAt c env (ms j) s st g (ms (j + 1)) act) : sources j = .strand s := by
  have step := path.taken j lt
  have reach := b.running.1
  have here := b.running.2.2.1
  have live : sources j ≠ .terminate := by
    intro eq
    rw [eq] at step
    obtain ⟨y, hy, h, hh, e⟩ := b.begun
    rw [HeldLive.terminateStrands step] at hy
    exact b.fresh y hy h hh e
  obtain ⟨x, _, move⟩ := StrandTrace.moves reach step live
  have look := move.before
  have same : s = (sources j).concerns := by
    obtain ⟨_, y, hy, ha, side⟩ := begun_fresh b
    have found := strand?_of_nodup (strandIds_nodup (path.cut (k := j + 1) lt).reaches) hy
    rcases side with own | ⟨absent, _⟩
    · apply Classical.byContradiction
      intro ne
      rw [own] at found
      have eq := Option.some.inj (found.symm.trans (StrandSteps.otherKeeps reach step here ne))
      subst y
      obtain ⟨h, hh, e⟩ := mem_framed.mp ha
      exact b.fresh st (List.mem_of_find?_eq_some here) h hh e
    · have ne : y.id ≠ s := fun eq => by rw [eq, here] at absent; cases absent
      have other : y.id ≠ (sources j).concerns := fun eq => by rw [eq, look] at absent; cases absent
      obtain ⟨_, child⟩ := StrandOrigins.started (src := .strand s) reach b.step (fun h => by cases h) ne absent found
      obtain ⟨_, selected⟩ := StrandOrigins.started reach step live other absent found
      exact StrandOrigins.runningApart reach here look (Lineage.sameEdge (child.symm.trans selected)).1
  cases src : sources j with
  | terminate => exact absurd src live
  | strand t =>
    rw [src] at same
    exact congrArg StepSource.strand same.symm
  | host t =>
    rw [src] at same step
    change s = t at same
    subst t
    obtain ⟨_, _, _, _, _, _, _, _, hostLook, _, _, _, _, _, _, _, _, host⟩ := StepQueue.host_shape step
    obtain rfl := Option.some.inj (here.symm.trans hostLook)
    rw [b.running.2.2.2.2.1] at host
    cases host

/-- Discharge the two source-sensitive inputs at their actual turns. -/
theorem incomingOfSelected {sources : Nat → StepSource} (path : SelectedPrefix c env ms sources n)
    (A : SelectedIncoming prog c r J R env e ms n sources runs) :
    IncomingCalls prog c r J R env e ms n runs := by
  refine { A with passed := ?_, positions := ?_ }
  · intro j eq s st g act gn k gf gb site callee begins
    exact A.passed j eq s st g act gn k gf gb site callee begins (beginningSource path (by omega) begins)
  · intro s st fr fn i f b running at'
    obtain ⟨calls, members, entry⟩ := A.positions s st fr fn i f b running at'
    refine ⟨?_, ?_, entry⟩
    · rintro u t x g v gn k gf gb site ch w cv q y ts l us begins ⟨j, lt, rfl, rfl⟩
      exact calls _ t x g _ gn k gf gb site ch w cv q y ts l us begins
        ⟨j, lt, rfl, rfl, beginningSource path lt begins⟩
    · rintro u t x g v k w cv y ts us begins ⟨j, lt, rfl, rfl⟩
      exact members _ t x g _ k w cv y ts us begins ⟨j, lt, rfl, rfl, beginningSource path lt begins⟩

theorem arrivalOfSelected {sources : Nat → StepSource} (path : SelectedPrefix c env ms sources n)
    (A : SelectedCallArrival prog c r J R env e tc pr nodeOf val ms n sources runs) :
    CallArrival prog c r J R env e tc pr nodeOf val ms n runs :=
  ⟨incomingOfSelected path A.toSeparationInputs, A.answers⟩

theorem callsOnSelected (B : CallBasis prog c r e tc pr vm nodeOf val)
    {sources : Nat → StepSource} (path : SelectedPrefix c env ms sources n) (ordered : NoneTaken (ms n))
    (arrive : ∀ j, j ≤ n → (∀ q, q < j → CallsAt prog c r J R env e tc pr nodeOf val ms q runs) →
      SelectedCallArrival prog c r J R env e tc pr nodeOf val ms j sources runs) :
    ∀ j, j ≤ n → CallsAt prog c r J R env e tc pr nodeOf val ms j runs :=
  callsOnPrefixes B path ordered fun j le before => arrivalOfSelected (path.cut le) (arrive j le before)

/-- Host controls have no new activation. The path comparisons already hold
at this turn, with the row and range answers of this same prefix. -/
theorem CallsAt.comparedPathsApart (h : CallsAt prog c r J R env e tc pr nodeOf val ms n)
    (B : CallBasis prog c r e tc pr vm nodeOf val)
    (checked : CheckedRoutes prog c r env e ms n)
    (targets : CoverTargetsHeldAt c env prog r (ms n)) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {site : CallSite}
    {callee : Boundary T K}
    (run : RunningFrame c env (ms n) s st fr) (at_ : AtNode prog r fr.point fn i f b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee) :
    ComparedPathsApart r (ms n) fr fn i site callee :=
  comparedPathsApartAt B.laid.accepted B.paths B.cells B.written h.ordinary
    (fun _ _ _ running => h.arrival.formed _ (running_mem running).1 _ (running_mem running).2) targets
    h.rows.apart h.rows.ranges run at_.site at_.fn at_.body call resolved
    (h.writes checked run at_ call resolved)

/-- EFF-5's judgment of a call about to be made at the turn, in its store. The
values the call passes are asked of the row that runs there
(`ValueArgsRealizedAt`). -/
theorem CallsAt.argumentsApart (h : CallsAt prog c r J R env e tc pr nodeOf val ms n runs)
    (B : CallBasis prog c r e tc pr vm nodeOf val)
    (checked : CheckedRoutes prog c r env e ms n)
    (values : ValueArgsRealizedAt c env prog r (ms n)) (targets : CoverTargetsHeldAt c env prog r (ms n)) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {site : CallSite}
    {callee : Boundary T K} {store : Store} {evs : List RowEvent} {ctl : Control P} {args : List (String × Held)}
    (run : RunningFrame c env (ms n) s st fr) (at_ : AtNode prog r fr.point fn i f b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee)
    (ran : execRow st.reach (Code.rowAt c fr.point fr.act) (ms n).store [] = .ok store evs ctl)
    (passed : ctl.passed = some args) : ArgumentsApart r (ms n) fr fn i site callee args :=
  argumentsApartAt B.laid.accepted values B.paths B.cells B.written h.ordinary
    (fun _ _ _ running => h.arrival.formed _ (running_mem running).1 _ (running_mem running).2) targets
    h.rows.apart h.rows.ranges run at_.site at_.fn at_.body call resolved ran passed
    (h.writes checked run at_ call resolved)

section Replace

variable {v : Machine P → Frame P → Valuation} {sources : Nat → StepSource}

/-- Forget the extra source comparisons in a completed turn before
transporting the inputs used by the selected induction. -/
theorem selectArrival (sources : Nat → StepSource)
    (a : CallArrival prog c r J R env e tc pr nodeOf val ms n runs) :
    SelectedCallArrival prog c r J R env e tc pr nodeOf val ms n sources runs := by
  refine ⟨{ a.toSeparationInputs with passed := ?_, positions := ?_ }, a.answers⟩
  · intro j eq s st g act gn k gf gb site callee begins _
    exact a.passed j eq s st g act gn k gf gb site callee begins
  · intro s st fr fn i f b running at_
    obtain ⟨calls, members, entry⟩ := a.positions s st fr fn i f b running at_
    refine ⟨?_, ?_, entry⟩
    · rintro u t x g v gn k gf gb site ch w cv q y ts l us begins ⟨j, lt, hu, hv, _⟩
      exact calls u t x g v gn k gf gb site ch w cv q y ts l us begins ⟨j, lt, hu, hv⟩
    · rintro u t x g v k w cv y ts us begins ⟨j, lt, hu, hv, _⟩
      exact members u t x g v k w cv y ts us begins ⟨j, lt, hu, hv⟩

omit [TypeSys T] [ContractReads K] [Code C P] in
private theorem writeAt {m : Machine P} {g : Frame P} {store : Store} {w : Place}
    (eq : v m = r.val m) (old : r.WriteNames prog m g store w) :
    ({ r with val := v } : Realization T P).WriteNames prog m g store w := by
  obtain ⟨fn, k, f, b, at_, lt, x, mem, write, names⟩ := old
  rw [← eq] at names
  exact ⟨fn, k, f, b, ⟨at_.site, at_.fn, at_.body⟩, lt, x, mem, write, names⟩

omit [TypeSys T] [ContractReads K] in
private theorem changesAt (same : ∀ i ≤ n, v (ms i) = r.val (ms i))
    (old : StorageChangesNamedAt c env prog r e ms n) :
    StorageChangesNamedAt c env prog { r with val := v } e ms n := by
  refine ⟨?_, fun act used j s st g gn k gf gb site paths a lt begins at_ call arg mem => ?_, old.2.2⟩
  rotate_left
  · have kept := old.2.1 act used j s st g gn k gf gb site paths a lt begins ⟨at_.site,at_.fn,at_.body⟩ call arg mem
    rw [← same j (Nat.le_of_lt lt)] at kept
    exact kept
  intro act w used storage
  have prev : r.ArgumentStorage c env prog e ms n act w := by
    rcases storage with ⟨j,s,st,g,gn,k,gf,gb,site,paths,a,lt,begins,at_,call,arg,mem,steps⟩ | entry
    · refine .inl ⟨j,s,st,g,gn,k,gf,gb,site,paths,a,lt,begins,⟨at_.site,at_.fn,at_.body⟩,call,arg,mem,?_⟩
      rw [← same j (Nat.le_of_lt lt)]
      exact steps
    · exact .inr entry
  rcases old.1 act w used prev with kept | ⟨src,s,st,fr,rest,step,who,lookup,due,frames,root,how⟩
  · exact .inl kept
  refine .inr ⟨src,s,st,fr,rest,step,who,lookup,due,frames,root,?_⟩
  rcases how with localRoot | ⟨q,y,g,le,run,id,last,names⟩ | ⟨j,y,g,next,lt,begins,waits,names⟩
  · exact .inl localRoot
  · exact .inr (.inl ⟨q,y,g,le,run,id,last,writeAt (same q le) names⟩)
  · exact .inr (.inr ⟨j,y,g,next,lt,begins,waits,writeAt (same j (Nat.le_of_lt lt)) names⟩)

omit [TypeSys T] [ContractReads K] [Code C P] in
private theorem passedAt {m u : Machine P} {g : Frame P} {gn : String} {k : Nat}
    {callee : Boundary T K} {args : List CallArg} {act : ActId}
    (eq : v m = r.val m) (old : PassedPathsStand r m g gn k callee args u act) :
    PassedPathsStand { r with val := v } m g gn k callee args u act := by
  unfold PassedPathsStand PassedPaths Realization.selectedSeen Realization.StillSelects at old
  rw [← eq] at old
  exact old

/-- Transport the evidence supplied for a turn. Every use of an earlier
value has an index, including the entry comparison at index zero. -/
theorem SelectedCallArrival.replaceValues
    (a : SelectedCallArrival prog c r J R env e tc pr nodeOf val ms n sources runs)
    (path : SelectedPrefix c env ms sources n)
    (same : ∀ i ≤ n, v (ms i) = r.val (ms i)) (now : v (ms n) = val (ms n)) :
    SelectedCallArrival prog c { r with val := v } J R env e tc pr nodeOf v ms n sources runs := by
  refine ⟨⟨a.rows, ⟨a.refs.entries, a.refs.referents, ?_⟩, ?_, a.states, a.opened, ?_, a.formed, ?_,
    ?_, a.separates, a.permitted⟩, ?_⟩
  · intro j s st g act gn k gf gb a' x u begins lt at_
    exact a.refs.members j s st g act gn k gf gb a' x u begins lt ⟨at_.site,at_.fn,at_.body⟩
  · intro j eq s st g act gn k gf gb site callee begins source at_ call boundary
    exact passedAt (same j (by omega))
      (a.passed j eq s st g act gn k gf gb site callee begins source ⟨at_.site,at_.fn,at_.body⟩ call boundary)
  · intro q eq
    exact changesAt (fun j le => same j (by omega)) (a.changes q eq)
  · intro s st fr fn i f b run at_
    obtain ⟨calls, members, entry⟩ := a.positions s st fr fn i f b run ⟨at_.site,at_.fn,at_.body⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro u t x g z gn k gf gb site ch w cv q y ts l us begins ⟨j,lt,rfl,rfl,src⟩ node call callee paths
      have eq := same j (Nat.le_of_lt lt)
      have before : PassedPaths r (ms j) g gn k f.boundary site.args (ms (j+1)) fr.act ch := by
        unfold PassedPaths Realization.selectedSeen
        rw [← eq]
        exact paths
      intro compared root here there tail
      have pos := calls _ t x g _ gn k gf gb site ch w cv q y ts l us begins ⟨j,lt,rfl,rfl,src⟩
        ⟨node.site,node.fn,node.body⟩ call callee before compared root here there tail
      rw [← same n (Nat.le_refl _), ← eq] at pos
      exact pos
    · rintro u t x g z k w cv y ts us begins ⟨j,lt,rfl,rfl,src⟩ node call pair here there
      have pos := members _ t x g _ k w cv y ts us begins ⟨j,lt,rfl,rfl,src⟩
        ⟨node.site,node.fn,node.body⟩ call pair here there
      rw [← same n (Nat.le_refl _), ← same j (Nat.le_of_lt lt)] at pos
      exact pos
    · intro first w cv x ts us pair here there
      have pos := entry first w cv x ts us pair here there
      have start := same 0 (Nat.zero_le _)
      rw [path.start] at start
      rw [← same n (Nat.le_refl _), ← start] at pos
      exact pos
  · cases runs with
    | false => exact True.intro
    | true =>
      intro s st g members cells next fn i f b run site overlap node
      exact a.viewed s st g members cells next fn i f b run site overlap ⟨node.site,node.fn,node.body⟩
  · unfold StateAnswersAt
    rw [now]
    exact a.answers

/-- Projection agreement in the basis uses valuations even outside the
completed prefix. Transport the conclusions at their actual turns, where
the old and new valuations agree. -/
theorem CallsAt.replaceValues (h : CallsAt prog c r J R env e tc pr nodeOf val ms n runs)
    (path : SelectedPrefix c env ms sources n)
    (same : ∀ i ≤ n, v (ms i) = r.val (ms i)) (now : v (ms n) = val (ms n)) :
    CallsAt prog c { r with val := v } J R env e tc pr nodeOf v ms n runs := by
  have current := same n (Nat.le_refl _)
  have entry : EntryCallKeptAt c env prog { r with val := v } e ms n := by
    intro used fn f b j at_
    exact h.paths.entry used fn f b (j := j) ⟨at_.site, at_.fn, at_.body⟩
  have answers : AnswersHoldAt c env { r with val := v } (ms n) := by
    have old := h.ordinary
    unfold AnswersHoldAt at old
    rw [← current] at old
    exact old
  have arrival := SelectedCallArrival.replaceValues (selectArrival sources h.arrival) path same now
  refine ⟨arrivalOfSelected path arrival,
    ⟨?_, entry⟩, ?_, ?_, ⟨?_, entry⟩, ⟨?_, ?_, ?_⟩, answers, ?_, callsJudgedTruly answers,
    launchesJudgedTruly answers (fun _ _ _ _ _ _ _ _ => rfl)⟩
  · intro act used j s st g gn k gf gb site f b begins lt at_ call fn body
    have old := h.paths.called act used j s st g gn k gf gb site f b begins lt
      ⟨at_.site, at_.fn, at_.body⟩ call fn body
    unfold PassedPaths Realization.selectedSeen Realization.StillSelects at old
    rw [← same j (Nat.le_of_lt lt)] at old
    exact old
  · intro checked s st fr fn i f b site callee run at_ call boundary x mem write l resolved
    have routes : CheckedRoutes prog c r env e ms n :=
      ⟨fun fn f b j node => checked.entry fn f b (j := j) ⟨node.site, node.fn, node.body⟩,
        fun j le s st g gn k gf gb site callee run node =>
          checked.call j le s st g gn k gf gb site callee run ⟨node.site, node.fn, node.body⟩⟩
    exact h.writes routes run ⟨at_.site, at_.fn, at_.body⟩ call boundary x mem write l resolved
  · have old := h.keptRows
    unfold KeptRowApartAt at old
    rw [← current] at old
    exact old
  · intro act used q s st fr fn i f b le run id at_
    obtain ⟨calls, members, first⟩ := h.selected.called act used q s st fr fn i f b le run id
      ⟨at_.site, at_.fn, at_.body⟩
    refine ⟨?_, ?_, first⟩
    · intro j t x g gn k gf gb site begins lt node call callee
      have old := calls j t x g gn k gf gb site begins lt ⟨node.site, node.fn, node.body⟩ call callee
      unfold PassedPaths Realization.selectedSeen Realization.StillSelects at old
      rw [← same j (Nat.le_trans (Nat.le_of_lt lt) le)] at old
      exact old
    · intro j t x g k begins lt node
      exact members j t x g k begins lt ⟨node.site, node.fn, node.body⟩
  · have old := h.rows.apart
    unfold RowApartHoldsAt at old
    rw [← current] at old
    exact old
  · have old := h.rows.ranges
    unfold RowRangesApartHoldsAt at old
    rw [← current] at old
    exact old
  · have old := h.rows.own
    unfold OwnEntriesApartHoldsAt at old
    rw [← current] at old
    exact old
  · unfold ProvesHoldsAt
    rw [now]
    exact h.proves

/-- Keep every completed turn under an extension of the prefix valuation. -/
theorem callsWithValues (B : CallBasis prog c r e tc pr vm nodeOf val)
    (path : SelectedPrefix c env ms sources n) (_ordered : NoneTaken (ms n))
    (old : ∀ j ≤ n, CallsAt prog c r J R env e tc pr nodeOf val ms j runs)
    (same : ∀ j ≤ n, v (ms j) = val (ms j)) :
    ∀ j ≤ n, CallsAt prog c { r with val := v } J R env e tc pr nodeOf v ms j runs := by
  have agree : ∀ j ≤ n, v (ms j) = r.val (ms j) :=
    fun j le => (same j le).trans (funext fun f => (B.alike.values _ f).symm)
  exact fun j le => (old j le).replaceValues (path.cut le)
    (fun k hk => agree k (Nat.le_trans hk le)) (same j le)

theorem callsAfterExtension (B : CallBasis prog c r e tc pr vm nodeOf val)
    (next : SelectedPrefix c env ms sources (n+1)) (ordered : NoneTaken (ms n))
    (old : ∀ j ≤ n, CallsAt prog c r J R env e tc pr nodeOf val ms j runs)
    (choice : Frame P → Valuation) :
    ∃ v, (∀ j ≤ n, v (ms j) = val (ms j)) ∧ v (ms (n+1)) = choice ∧
      ∀ j ≤ n, CallsAt prog c { r with val := v } J R env e tc pr nodeOf v ms j runs := by
  obtain ⟨v, same, fresh⟩ := ArrivalValues.extendValues next val choice
  exact ⟨v, same, fresh, callsWithValues B (next.cut (Nat.le_succ _)) ordered old same⟩

end Replace

end CallProof
end Kernel
