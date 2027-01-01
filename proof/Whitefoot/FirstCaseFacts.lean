module

public import Whitefoot.FactsClosure
public import Whitefoot.FirstCaseDivisionFacts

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

end Kernel
