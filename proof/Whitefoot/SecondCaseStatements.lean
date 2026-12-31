module

public import Whitefoot.SecondCaseBodies
public import Whitefoot.StateAcceptance
public import Whitefoot.OwnStatements

/-!
# The second whole program's statements

`SecondCaseProof/` proves parsing and acceptance for the program and
identifies the failed bound when the requirement is removed.
`SecondCaseWalk.lean` proves safety, exit and coverage of the rows.
`SecondCaseOwnership.lean` proves the conditional ownership statement.
Its instance in `Fixtures/SecondCaseOwnership.lean` uses the lowered
transcription, with the offset captured at each access and the recorded
arrivals at every running frame. Both codes use the machine array
layout [WIN-1].
See `research/investigations/places-and-progress/SECOND-CASE.md`.
-/

@[expose] public section


namespace Kernel

open SecondCaseBody

/-- The program's bytes derive its tree by chapter 3 [GRAM-1, GRAM-2]. -/
def SecondCaseParses : Prop :=
  ∃ toks, judgeRecord .source secondCaseBytes = .derived secondCaseTree toks

/-- Report incomplete contract and call projections separately from a
failed judgment. Keep OP-4 failures in occurrence order. -/
structure SecondCaseJudgment where
  unreadableContracts : List String := []
  incompleteFlow : List SourcePt := []
  missingCalls : List (SPt × String) := []
  unformedCalls : List (SPt × String) := []
  unformedSteps : List SPt := []
  others : Bool
  failures : List (IndexUse × IndexFailure) := []

/-- All components of the judgment after parsing must pass. -/
def SecondCaseJudgment.accepts (d : SecondCaseJudgment) : Bool :=
  d.unreadableContracts.isEmpty && d.incompleteFlow.isEmpty && d.missingCalls.isEmpty &&
    d.unformedCalls.isEmpty && d.unformedSteps.isEmpty && d.others && d.failures.isEmpty

/-- Identify every failed occurrence and require the OP-4 payload and
disposition for an underived bound. -/
def SecondCaseJudgment.onlyUnprovedAt (d : SecondCaseJudgment) (sites : List (Nat × Nat × Bool)) : Bool :=
  d.failures.map (fun (u, _) => (u.fn, u.node, u.inTarget)) == sites &&
  d.failures.all fun (_, failure) =>
    match failure with
    | .op4 (.reject "OP-4" .semantic "offset" (.subscript (.bounds .unproved)) (some .given)) => true
    | _ => false

/-- The two trees differ only in the requirement. Their chapter 7 events
are identical. Each tree gives its own views, contracts and states.
Chapter 8 judges indexed reads and targets [OP-4, SET-1]. Chapter 9's
calls owe their instantiated requirements in the caller [REL-6]. -/
def secondCaseChecks (tree : Tree) (pr : Nat → Nat → Query String → Bool) : SecondCaseJudgment := Id.run do
  let src := readSource tree
  let unreadableContracts := src.decls.filterMap fun decl =>
    if decl.prod == "fn_decl" && (writtenContract decl).isNone then some (readFn decl).name else none
  if !unreadableContracts.isEmpty then
    return { unreadableContracts, others := false }
  let sym := secondCaseSymOf src
  let states := statesOf sym secondCaseDerives
  let incomplete := incompleteFlow secondCaseParams src sym states
  let missing := missingCalls secondCaseParams (secondCaseStateParams src) src sym
  let unformed := unformedCalls sym states
  let steps := unformedSteps sym secondCaseDerives states
  if !incomplete.isEmpty || !missing.isEmpty || !unformed.isEmpty || !steps.isEmpty then
    return { incompleteFlow := incomplete, missingCalls := missing, unformedCalls := unformed, unformedSteps := steps,
             others := false }
  let others := (giveFailures tree).isEmpty &&
    (sourceRejections secondCaseParams src secondCaseTyping).isEmpty &&
    accepted secondCaseCells pr secondCaseProg &&
    (callRejections sym secondCaseDerives).isEmpty
  let failures := secondCaseIndices.filterMap fun u => (u.failure states pr).map (u, ·)
  return { others, failures }

/-- The combined judgment for W. -/
def secondCaseDecision : SecondCaseJudgment := secondCaseChecks secondCaseTree secondCasePr

/-- The combined judgment without the requirement, with answers derived
from the states of that variant. -/
def secondCaseUnboundDecision : SecondCaseJudgment :=
  secondCaseChecks secondCaseUnboundTree (secondCasePrIn secondCaseUnboundStates)

/-- Parsing, GIVE-1, the chapter 12 views, ownership, both OP-4 bounds
and the REL-6 call obligations all pass. -/
def SecondCaseAccepted : Prop :=
  SecondCaseParses ∧ secondCaseDecision.accepts = true

/-- The variant parses and the other judgments pass. Only the assignment
in `fill` loses its bound, while the read in `total` remains admitted. -/
def SecondCaseRequirementNeeded : Prop :=
  (∃ toks, judgeRecord .source (linesBytes secondCaseUnboundLines) = .derived secondCaseUnboundTree toks) ∧
  secondCaseUnboundDecision.others = true ∧ secondCaseUnboundDecision.accepts = false ∧
  secondCaseUnboundDecision.onlyUnprovedAt [(1, 3, true)] = true

/-- No execution of the rows' code, in any order of its inputs, has a stuck
strand or a race [SAFE-1, SAFE-3]. -/
def SecondCaseSafe : Prop :=
  ∀ env, SafeRuns secondCaseCode env

/-- Every execution of the rows' code that reaches a machine at which no
source steps, and that the host did not end by terminating it, has ended
there with status 0 [EXEC-8]. -/
def SecondCaseEnds : Prop :=
  ∀ (env : Env) (m : Machine SourcePt),
    Reaches secondCaseCode env.unordered (Machine.start secondCaseCode) m →
      Final secondCaseCode env.unordered m → m.endedByHost = false →
        m.ended = some [(.owned (exitStatusValue 0))]

/-- Every ready strand of every execution of the rows' code is covered by the
state part L8 derives at its point [STATE-1]. -/
def SecondCaseCovered : Prop :=
  ∀ env, CoveredRuns secondCaseStateSetting secondCaseSym secondCaseCode env secondCaseDerives ValidityDigest.ofTrace
    secondCaseSym.joinOf secondCaseSym.preds secondCaseSym.opens referentBinding SPt.of

/-- A code's realized run of the program's transcription, with part L8's
answers. -/
def secondCaseRealized {C P : Type} (c : C) (env : Env) (nodeOf : NodeMap P String)
    (val : Machine P → Frame P → Valuation) : Realized C P String :=
  { code := c, env, tc := secondCaseCells, pr := secondCasePr, prog := secondCaseProg, nodeOf, val }

/-- W has no named constants. At a reached, recorded and race-free machine
of a realization, up to the first launch that takes a site's permission,
acceptance supplies the written bounds, variant checks,
step types and absence of window parts for the first events. The named
ownership statements and the answers proved on the same recorded arrivals
give values in the places a subscript selects [WIN-1], values for live
bindings [OWN-1] and existing targets for valid references [REF-2]. -/
def SecondCaseOwnership : Prop :=
  ∀ (C P : Type) [Code C P] [BEq P] [PointReading P] (c : C) (env : Env) (nodeOf : NodeMap P String)
    (val : Machine P → Frame P → Valuation),
    SecondCaseAccepted → NoHoleObserved → ConsumedNotReused → ValidReferenceExists → ProvesHoldsOfCover →
    RealizesProgram c env secondCaseCells secondCasePr secondCaseProg nodeOf val →
    RunningCovered secondCaseReading c env nodeOf secondCaseStateAt →
    LocalDerivationSound secondCaseReading c env nodeOf secondCaseStateAt secondCaseProg secondCasePr
      secondCaseDerives →
    QueryAgrees secondCaseReading c env nodeOf secondCaseStateAt secondCaseProg secondCasePr secondCaseCells val →
    ∀ (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P) (fn j : Nat),
      Reaches c env (Machine.start c) m → NoneTaken m →
      PassedFacts c env secondCaseCells secondCasePr secondCaseProg nodeOf m → m.record = true →
      ¬ Race m.trace → RunningFrame c env m s st f → nodeOf f.point = some (fn, j) →
      (∀ (b : Body String) (nd : Node String), secondCaseProg[fn]? = some b → b.nodes[j]? = some nd →
        ∀ e ∈ nd.evs.head?.toList, ∀ p ∈ e.places, ∀ (base : RPlace String) (t : String) (i : Sym),
          p = base.extend [.index t i] →
          ∀ sel, resolvePlace secondCaseCells b (val m f) m.store f.readAct p = some sel →
            ∀ q ∈ sel.places, m.store.holds q = true) ∧
      (∀ (a : AState String) (x : String), (secondCaseRealized c env nodeOf val).stateAt fn j = some a →
        x ∈ a.live → m.store.holds (Place.binding f.readAct x) = true) ∧
      (∀ (an : Analysis String) (r : String), (secondCaseRealized c env nodeOf val).analysis fn = some an →
        staticValid an j r = true → ∀ q ∈ heldTargets m.store (.binding f.readAct r), m.store.placeExists q = true)

end Kernel
