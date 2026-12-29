import Whitefoot.CallProof.Kept
import Whitefoot.CallProof.Arguments
import Whitefoot.CallProof.KeyAnswers
import Whitefoot.LaunchFrames
import Whitefoot.SafetyProof.SelectedPrefix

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
-/

namespace Kernel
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
  passed : ∀ j, n = j + 1 → PassedOn c env prog r ms j
  states : PassedStatesHeldAt c env r ms n
  opened : OpenedStatesApartAt c env r (ms n)
  changes : ∀ q, n = q + 1 → StorageChangesNamedAt c env prog r e ms q
  formed : FramesHoldReferencesAt (ms n)
  positions : PositionsOn c env prog r ms n
  viewed : RunsViewedAt c env prog r R (ms n)
  separates : ∀ s st g members cells next, RunningFrame c env (ms n) s st g →
    AtSite c (ms n) st g members cells next → env.overlap g.origin ((ms n).counts g.origin).sites = true →
    R.SeparatesAt J g.point
  permitted : ∀ st g members cells next, AtSite c (ms n) st g members cells next →
    env.overlap g.origin ((ms n).counts g.origin).sites = true → (R.views g.point).permits J = true
  answers : StateAnswersAt c env tc pr nodeOf val (ms n)

/-- What is concluded of the calls at turn `n`, with what the arrival gave. -/
structure CallsAt (prog : Prog T K) (c : C) (r : Realization T P) (J : Judges Q) (R : RunReading P Q T) (env : Env)
    (e : EntryCall T) (tc : TypeCells T) (pr : Nat → Nat → Query T → Bool) (nodeOf : P → Option (Nat × Nat))
    (val : Machine P → Frame P → Valuation) (ms : Nat → Machine P) (n : Nat) : Prop where
  arrival : CallArrival prog c r J R env e tc pr nodeOf val ms n
  paths : PathsKept prog c r env e ms n
  selected : ArgumentsStillSelectAt c env prog r e ms n
  rows : RowsAt c env prog r (ms n)
  ordinary : AnswersHoldAt c env r (ms n)
  proves : ProvesHoldsAt c env tc pr nodeOf val (ms n)
  judged : CallsJudgedTrulyAt c env prog r (ms n)
  launches : LaunchesJudgedTrulyAt c env prog r J R (ms n)

/-- A member of a run whose permission was taken is still listed at a later
turn, so none began before one that lists none. -/
theorem none_began (run : RunTo c env ms n) (ordered : NoneTaken (ms n)) {j : Nat} {s : StrandId} {st : Strand P}
    {g : Frame P} {y : StrandId} {key : MemberKey} (h : MemberBegins c env ms n j s st g y key) : False := by
  have no := ordered _ (members_of_reaches (run.started h.lt) (run.reaches h.lt (Nat.le_refl _)) h.listed)
  exact Bool.noConfusion (no.symm.trans h.taken)

/-- The premises of the path, row and range conclusions at turn `n`, from the
arrivals of the sequence up to it, and the call judgments of its earlier turns. -/
theorem given_of (B : CallBasis prog c r e tc pr vm nodeOf val) (run : RunTo c env ms n) (ordered : NoneTaken (ms n))
    (before : ∀ q, q < n → CallsAt prog c r J R env e tc pr nodeOf val ms q)
    (A : CallArrival prog c r J R env e tc pr nodeOf val ms n) : Given prog c r J R env e ms n := by
  have upto : ∀ q, q ≤ n → CallArrival prog c r J R env e tc pr nodeOf val ms q := by
    intro q le
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact (before q lt).arrival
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
    passed := fun j lt => (upto (j + 1) lt).passed j rfl
    states := fun q le => (upto q le).states
    changes := fun q lt => (upto (q + 1) lt).changes q rfl
    formed := fun q le => (upto q le).formed
    nodes := fun q le =>
      let here := upto q le
      ⟨here.positions, missOpened here.states, here.opened⟩
    answers := fun q lt => (before q lt).judged }

/-- One turn of an execution. The first turn has no earlier one, and takes the
entry's paths from the call that starts the execution (`Given.kept`). -/
theorem callsStep (B : CallBasis prog c r e tc pr vm nodeOf val) (run : RunTo c env ms n) (ordered : NoneTaken (ms n))
    (before : ∀ q, q < n → CallsAt prog c r J R env e tc pr nodeOf val ms q)
    (A : CallArrival prog c r J R env e tc pr nodeOf val ms n) :
    CallsAt prog c r J R env e tc pr nodeOf val ms n := by
  have G := given_of B run ordered before A
  have paths : PathsKept prog c r env e ms n := by
    cases n with
    | zero => exact G.kept
    | succ k => exact G.step (before k (Nat.lt_succ_self k)).paths
  have H := G.setting paths
  have answers := ordinaryAnswers H B.alike A.answers
  exact {
    arrival := A
    paths := paths
    selected := H.passed
    rows := G.rowsAt H.passed ordered
    ordinary := answers
    proves := everyAnswer H B.unkeyed ordered B.alike A.answers
    judged := callsJudgedTruly answers
    launches := launchesJudgedTruly answers }

/-- Close the call induction on this prefix. Later turns may use earlier
judgments, including the actual step at which an activation began. -/
theorem callsOnPrefixes (B : CallBasis prog c r e tc pr vm nodeOf val)
    {sources : Nat → StepSource} (path : SelectedPrefix c env ms sources n) (ordered : NoneTaken (ms n))
    (arrive : ∀ j, j ≤ n → (∀ q, q < j → CallsAt prog c r J R env e tc pr nodeOf val ms q) →
      CallArrival prog c r J R env e tc pr nodeOf val ms j) :
    ∀ j, j ≤ n → CallsAt prog c r J R env e tc pr nodeOf val ms j := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro le
    have before := fun q (lt : q < j) => ih q lt (Nat.le_trans (Nat.le_of_lt lt) le)
    exact callsStep B (path.cut le).run
      (fun y hy => ordered y (members_of_reaches (path.cut le).reaches (path.run.reaches le (Nat.le_refl _)) hy))
      before (arrive j le before)

/-- EFF-5's judgment of a call about to be made at the turn, in its store. The
values the call passes are asked of the row that runs there
(`ValueArgsRealizedAt`). -/
theorem CallsAt.argumentsApart (h : CallsAt prog c r J R env e tc pr nodeOf val ms n)
    (B : CallBasis prog c r e tc pr vm nodeOf val)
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

end CallProof
end Kernel
