module

public import Whitefoot.StateProof.Extend.Base
public import Whitefoot.StateProof.Measures
public import Whitefoot.StateProof.PlainMeasures

/-! # One valuation that covers an arrival and types what its state measures

`Measured` is what a run of a program keeps of each arrival it reaches
(`Reader.Seen`). The theorems that carry it over an edge are in
`MeasuredArrival.lean`, and those of a join's carried forms in
`JoinMeasures.lean`. -/

@[expose] public section


namespace Kernel.StateProof
open Extend

variable {σ : StateSetting}

/-- A later join may reuse a carried relation as a source of state forms. -/
def CarriedTyped (s : State σ) (v : SValuation) : Prop :=
  ∀ c ∈ s.carried, ∀ p ∈ c.rel.valueMeasures, TypedName s v p.1

/-- The valuation `v` meets the condition `prior` on an arrival's inputs, the
state `s` covers the arrival `a` under it, and it types what the state
measures and what its carried forms do. -/
structure Measured (s : State σ) (a : ArrivalAt σ) (prior : SValuation → Prop) (v : SValuation) : Prop where
  wf : WF s
  input : prior v
  stores : StoresFold a
  covered : CoversUnder σ s a v
  typed : MeasuresTyped σ s v
  holds : CarriedHold σ s v a.entry a.store a.history
  carried : CarriedTyped s v

end Kernel.StateProof
