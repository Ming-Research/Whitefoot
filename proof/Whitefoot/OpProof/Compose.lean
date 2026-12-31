module

public import Whitefoot.OpProof.Hull
public import Whitefoot.OpProof.FactsExact
public import Whitefoot.OpProof.FactsOther
public import Whitefoot.OpProof.Singles

/-!
# Soundness of the operation table's Result facts

The corner hull theorem supplies the premise of both integer groups.
The three groups together cover every scalar row's facts cell, and
`singleFacts_sound` its value at operands of one value.
-/

@[expose] public section


namespace Kernel

theorem resultFactsSoundExact : ResultFactsSoundExact :=
  FactsExact.resultFactsSoundExact_of_cornerHullExact cornerHullExact

theorem resultFactsSoundIntOther : ResultFactsSoundIntOther :=
  resultFactsSoundIntOther_of_cornerHullExact cornerHullExact

theorem resultFactsSound : ResultFactsSound := by
  intro inv o targs tys row rt lay c vs v hs ht hg ha hv he f hf
  obtain ⟨hmem, _, _⟩ := Op.select?_some hs
  rcases List.mem_append.mp hf with h | h
  · exact rowFactsSound_of_groups resultFactsSoundExact resultFactsSoundIntOther resultFactsSoundRest
      row hmem inv o targs tys rt lay c vs v hs ht hg ha hv he f h
  · exact singleFacts_sound row ht hg ha hv he f h

end Kernel
