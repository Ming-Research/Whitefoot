import Whitefoot.CallProof.Kept
import Whitefoot.CallProof.Arguments
import Whitefoot.CallProof.KeyAnswers
import Whitefoot.LaunchFrames
import Whitefoot.SafetyProof.PrefixInduction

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

The second takes the fourth of strictly earlier machines only. Those are all the
machines that reach the turn, on the given sequence or not, so what is asked of
them speaks of a machine alone (`CallFacts`). Nothing is asked of the turn's own
row or of a later machine. A turn at which no permission was taken may be about
to take the first one. What holds after that is #2118's.

Each turn's facts are of frames read in their own activations
(`PointReading.own`), as the paths, the rows and the call judgments are.
-/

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

/-- What turn `n` of an execution owes to the other parts on arrival. A field
about a pair of turns, or about how an activation began, speaks of this
sequence. `changes` is of the step that arrives. `permitted` is the condition on
the implementation's choice (`PermittedChoice`) at a launch about to be made. -/
structure CallArrival (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (ms : Nat → Machine P) (n : Nat) : Prop where
  rows : RowsStayLocalIn c env (ms n)
  refs : ReferencesKept c env prog r ms n
  passed : PassedPathsArriveAt c env prog r (ms n)
  states : PassedStatesHeldAt c env r ms n
  opened : OpenedStatesApartAt c env r (ms n)
  changes : ∀ q, n = q + 1 → StorageChangesNamedAt c env prog r e ms q
  formed : FramesHoldReferencesAt (ms n)
  positions : CoverPositionsKeptAt c env prog r (ms n)
  viewed : RunsViewedAt c env prog r R (ms n)
  separates : ∀ s st g members cells next, RunningFrame c env (ms n) s st g →
    AtSite c (ms n) st g members cells next → env.overlap g.origin ((ms n).counts g.origin).sites = true →
    R.SeparatesAt J g.point
  permitted : ∀ st g members cells next, AtSite c (ms n) st g members cells next →
    env.overlap g.origin ((ms n).counts g.origin).sites = true → (R.views g.point).permits J = true
  answers : StateAnswersAt c env tc pr nodeOf val (ms n)

/-- What the step reads of an earlier machine whose history is not the given
one. -/
structure CallFacts (prog : Prog T K) (c : C) (r : Realization T P) (env : Env) (m : Machine P) : Prop where
  positions : CoverPositionsKeptAt c env prog r m
  missed : ParametersMissOpenedStatesAt c env prog r m
  opened : OpenedStatesApartAt c env r m
  passed : PassedPathsArriveAt c env prog r m
  judged : CallsJudgedTrulyAt c env prog r m

/-- What is concluded of the calls at turn `n`, with what the arrival gave. -/
structure CallsAt (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (ms : Nat → Machine P) (n : Nat) : Prop where
  arrival : CallArrival prog c r J R env e tc pr nodeOf val ms n
  paths : PathsKept prog c r env e ms n
  writes : CheckedRoutes prog c r env e ms n →
    ∀ {s st fr fn i f b site callee}, RunningFrame c env (ms n) s st fr →
      AtNode prog r fr.point fn i f b → (b.node i).callSite? = some site →
      boundaryOf prog site.callee = some callee → CallWrites r (ms n) fr fn i site callee
  selected : ArgumentsStillSelectAt c env prog r e ms n
  rows : RowsAt c env prog r (ms n)
  ordinary : AnswersHoldAt c env r (ms n)
  proves : ProvesHoldsAt c env tc pr nodeOf val (ms n)
  judged : CallsJudgedTrulyAt c env prog r (ms n)
  launches : LaunchesJudgedTrulyAt c env prog r J R (ms n)

theorem CallsAt.facts (h : CallsAt prog c r J R env e tc pr nodeOf val ms n) : CallFacts prog c r env (ms n) :=
  ⟨h.arrival.positions, missOpened h.arrival.states, h.arrival.opened, h.arrival.passed, h.judged⟩

/-- A member of a run whose permission was taken is still listed at a later
turn, so none began before one that lists none. -/
theorem none_began (run : RunTo c env ms n) (ordered : NoneTaken (ms n)) {j : Nat} {s : StrandId} {st : Strand P}
    {g : Frame P} {y : StrandId} {key : MemberKey} (h : MemberBegins c env ms n j s st g y key) : False := by
  have no := ordered _ (members_of_reaches (run.started h.lt) (run.reaches h.lt (Nat.le_refl _)) h.listed)
  exact Bool.noConfusion (no.symm.trans h.taken)

/-- The premises of the path, row and range conclusions at turn `n`, from the
arrivals of the sequence up to it, the call judgments of its earlier turns, and
the facts of every machine strictly before it. -/
theorem given_of (B : CallBasis prog c r e tc pr vm nodeOf val) (run : RunTo c env ms n) (ordered : NoneTaken (ms n))
    (before : ∀ q, q < n → CallsAt prog c r J R env e tc pr nodeOf val ms q)
    (past : Before c env (CallFacts prog c r env) (ms n))
    (A : CallArrival prog c r J R env e tc pr nodeOf val ms n) : Given prog c r J R env e ms n := by
  have upto : ∀ q, q ≤ n → CallArrival prog c r J R env e tc pr nodeOf val ms q := by
    intro q le
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact (before q lt).arrival
    · exact A
  have facts : ∀ m, PassesThrough c env (ms n) m → CoverPositionsKeptAt c env prog r m ∧
      ParametersMissOpenedStatesAt c env prog r m ∧ OpenedStatesApartAt c env r m ∧ PassedPathsArriveAt c env prog r m :=
    Before.inclusive (K := fun m => CoverPositionsKeptAt c env prog r m ∧
      ParametersMissOpenedStatesAt c env prog r m ∧ OpenedStatesApartAt c env r m ∧ PassedPathsArriveAt c env prog r m) (fun u v src reach step rest =>
      let h := past u v src reach step rest
      ⟨h.positions, h.missed, h.opened, h.passed⟩) ⟨A.positions, missOpened A.states, A.opened, A.passed⟩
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
    launched := fun j st g members cells next lt site choice _ =>
      (upto j (Nat.le_of_lt lt)).permitted st g members cells next site choice
    runs := {
      viewed := fun j lt => (upto j (Nat.le_of_lt lt)).viewed
      separates := fun j s st g members cells next lt =>
        (upto j (Nat.le_of_lt lt)).separates s st g members cells next
      judged := fun j lt => (before j lt).launches
      listed := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ begins => (none_began run ordered begins).elim
      calls := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ begins => (none_began run ordered begins).elim
      waits := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ begins => (none_began run ordered begins).elim
      opens := B.opens
      passes := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ begins => (none_began run ordered begins).elim }
    passed := fun m₀ s st g m₁ act gn k gf gb site callee begins path => by
      have step : stepAt c env m₀ (.strand s) = some m₁ := begins.step
      exact (facts m₁ ⟨begins.running.1.tail step, path⟩).2.2.2 m₀ s st g act gn k gf gb site callee begins
    states := fun q le => (upto q le).states
    changes := fun q lt => (upto (q + 1) lt).changes q rfl
    formed := fun q le => (upto q le).formed
    -- Each fact is of a running frame, whose machine the execution reaches.
    nodes := fun m path =>
      ⟨fun s st fr fn i f b running => (facts m ⟨running.1, path⟩).1 s st fr fn i f b running,
        fun s st fr fn i f x a u v running => (facts m ⟨running.1, path⟩).2.1 s st fr fn i f x a u v running,
        fun s st fr fn i a a' t t' u v running =>
          (facts m ⟨running.1, path⟩).2.2.1 s st fr fn i a a' t t' u v running⟩
    answers := fun m src m' step path s st fr fn i f b site callee x y l l' running =>
      (past m m' src running.1 step path).judged s st fr fn i f b site callee x y l l' running }

/-- One turn of an execution. The first turn has no earlier one, and takes the
entry's paths from the call that starts the execution (`Given.kept`). -/
theorem callsStep (B : CallBasis prog c r e tc pr vm nodeOf val) (run : RunTo c env ms n) (ordered : NoneTaken (ms n))
    (before : ∀ q, q < n → CallsAt prog c r J R env e tc pr nodeOf val ms q)
    (past : Before c env (CallFacts prog c r env) (ms n))
    (A : CallArrival prog c r J R env e tc pr nodeOf val ms n) :
    CallsAt prog c r J R env e tc pr nodeOf val ms n := by
  have G := given_of B run ordered before past A
  have paths : PathsKept prog c r env e ms n := by
    cases n with
    | zero => exact G.kept
    | succ k => exact G.step (before k (Nat.lt_succ_self k)).paths
  have H := G.setting paths
  have answers := ordinaryAnswers H B.alike A.answers
  exact {
    arrival := A
    paths := paths
    writes := fun checked => H.callWrites checked
    selected := H.passed
    rows := G.rowsAt H.passed ordered
    ordinary := answers
    proves := everyAnswer H B.unkeyed ordered B.alike A.answers
    judged := callsJudgedTruly answers
    launches := launchesJudgedTruly answers fun _ _ _ _ _ _ _ _ => rfl }

/-- The earlier turns of the sequence, and the machines before its end, from
the conclusions about every sequence that ends before it. -/
theorem earlier (run : RunTo c env ms n)
    (past : Before c env (fun u => ∀ seq i, RunTo c env seq i → seq i = u →
      CallsAt prog c r J R env e tc pr nodeOf val seq i) (ms n)) :
    (∀ q, q < n → CallsAt prog c r J R env e tc pr nodeOf val ms q) ∧ Before c env (CallFacts prog c r env) (ms n) := by
  constructor
  · intro q lt
    obtain ⟨src, step⟩ := run.2 q lt
    exact past _ _ src (run.started (Nat.le_of_lt lt)) step (run.reaches lt (Nat.le_refl _)) ms q
      (run.before (Nat.le_of_lt lt)) rfl
  · intro u v src reach step rest
    obtain ⟨xs, ex⟩ := execution_of_reaches reach
    obtain ⟨seq, seqRun, last, _⟩ := indexed ex
    have h := (past u v src reach step rest seq _ seqRun last).facts
    rwa [last] at h

/-- The conclusions at every turn of every execution that has taken no
permission, where each arrival is given from what was concluded before it. -/
theorem callsOnPrefixes (B : CallBasis prog c r e tc pr vm nodeOf val)
    (arrive : ∀ ms n, RunTo c env ms n → NoneTaken (ms n) →
      (∀ q, q < n → CallsAt prog c r J R env e tc pr nodeOf val ms q) →
      Before c env (CallFacts prog c r env) (ms n) → CallArrival prog c r J R env e tc pr nodeOf val ms n)
    {ms : Nat → Machine P} {n : Nat} (run : RunTo c env ms n) (ordered : NoneTaken (ms n)) :
    CallsAt prog c r J R env e tc pr nodeOf val ms n :=
  indexedPrefixes (CallsAt prog c r J R env e tc pr nodeOf val)
    (fun ms n run ordered past =>
      let ⟨before, facts⟩ := earlier run past
      callsStep B run ordered before facts (arrive ms n run ordered before facts)) run ordered

/-- EFF-5's judgment of a call about to be made at the turn, in its store. The
values the call passes are asked of the row that runs there
(`ValueArgsRealizedAt`). -/
theorem CallsAt.argumentsApart (h : CallsAt prog c r J R env e tc pr nodeOf val ms n)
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

end CallProof
end Kernel
