module

public import Whitefoot.FactsClosure
public import Whitefoot.FirstCaseDivisionFacts
public import Whitefoot.StateProof.Described

/-!
# The first case's facts (part L14)

The facts the first case's states owe, stated with no free parameter: the
symbolic code is the one part L8 gives the first case's source
(`firstCaseSym`), the derivation the one derivation
(`firstCaseDerives`), the history the validity of references a trace gives (`ValidityDigest`), and the join points, their
predecessors, the referent bindings and the points those the code and its
rows give.

- `FirstCaseFacts`: under every environment with every order open, every
  strand of every machine of every execution that executes a row next is
  covered by the state of its point [STATE-1].
- `FirstCaseArrivalsCovered`: every arrival of every execution, read from
  its start, meets the state of its point; it follows from `FirstCaseFacts`
  by part L8's `covered_arrivals`, with no walk of its own.
- `FirstCaseFactsOfDescribed`: part L8's general route gives the same
  statement. Where the first case's symbolic code describes its code under
  every environment (`Describes`), and `StepStaysCovered` and its premises
  hold of the code, `FirstCaseFacts` follows by `DescribedRunsCovered`.
  The kernel's walk proves `FirstCaseFacts` without that route.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

/-- Every ready strand of every machine of every execution of the first
case, under any environment with every order open, is covered by the state
`firstCaseSym` gives its point [STATE-1]. -/
def FirstCaseFacts : Prop :=
  ∀ env : Env,
    CoveredRuns firstCaseStateSetting firstCaseSym firstCaseCode env.unordered firstCaseDerives
      ValidityDigest.ofTrace firstCaseSym.joinOf firstCaseSym.preds firstCaseSym.opens referentBinding SPt.of

/-- Every arrival of every execution of the first case, under any
environment with every order open, read from its start, meets the state
`firstCaseSym` gives its point [STATE-1]. -/
def FirstCaseArrivalsCovered : Prop :=
  ∀ (env : Env) ms, Execution firstCaseCode env.unordered ms →
    ∀ x ∈ arrivalsOf firstCaseStateSetting ValidityDigest.ofTrace firstCaseSym.joinOf firstCaseSym.preds firstCaseSym.opens
        referentBinding (fromStart ms),
      ∃ st, stateAt firstCaseSym firstCaseDerives (SPt.of x.1) = some st ∧ Covers firstCaseStateSetting st x.2

theorem firstCaseArrivalsCovered_of_facts (h : FirstCaseFacts) : FirstCaseArrivalsCovered := by
  intro env ms ex x hx
  exact covered_arrivals _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ms ex (h env ms ex) x hx trivial

/-- Part L8's general statements give the first case's facts: where its
symbolic code describes its code under every environment with every order
open, a step stays covered, and the code meets that statement's premises,
every ready strand of every execution is covered [STATE-1]. -/
def FirstCaseFactsOfDescribed : Prop :=
  StepStaysCovered → StateLaws firstCaseStateSetting →
    DerivesSound firstCaseStateSetting firstCaseDerives →
    HeadersAccepted firstCaseStateSetting firstCaseSym firstCaseDerives →
    CodeFormed firstCaseStateSetting firstCaseSym firstCaseDerives →
    (∀ env : Env, Describes firstCaseStateSetting firstCaseSym firstCaseCode env.unordered firstCaseDerives
      ValidityDigest.ofTrace firstCaseSym.joinOf firstCaseSym.preds firstCaseSym.opens referentBinding SPt.of) →
    FirstCaseFacts

theorem firstCaseFactsOfDescribed : FirstCaseFactsOfDescribed :=
  fun hstep laws sound headers formed desc env ms ex =>
    describedRunsCovered firstCaseStateSetting firstCaseSym firstCaseDerives
      ValidityDigest.ofTrace firstCaseSym.joinOf firstCaseSym.preds firstCaseSym.opens referentBinding SPt.of _
      hstep laws sound headers formed ms (desc env ms ex)

end Kernel
