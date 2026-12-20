import Whitefoot.OwnProofs.RowPrefixPositions
import Whitefoot.OwnProofs.RowPrefixBindings
import Whitefoot.OwnProofs.RowPrefixReferences
import Whitefoot.OwnProofs.RowPrefixWindows

namespace Kernel

/-- Each access of the execution has a static decomposition, and every matching
decomposition gives the facts in the store immediately before that access. -/
theorem rowPrefixCorrespondence : RowPrefixCorrespondence := by
  intro C P Ty _ _ d
  obtain ⟨boundaries, prefixPositions, accessPositions, _, _⟩ := rowPrefixPositions C P Ty d
  obtain ⟨sourceRecords, bindingFacts⟩ := rowPrefixBindings C P Ty d
  obtain ⟨accessReferences, _⟩ := rowPrefixReferences C P Ty d sourceRecords
  obtain ⟨takes, accessComparisons, finalComparison⟩ := rowPrefixWindows C P Ty d
  refine ⟨boundaries, ?_, ?_, finalComparison⟩
  · intro pre s prior boundary
    obtain ⟨eventIndex, accessCount, input, snapshot, splitAccesses, lastState⟩ :=
      prefixPositions pre s prior boundary
    obtain ⟨lookup, formations⟩ := bindingFacts pre s prior boundary
    refine ⟨eventIndex, accessCount, input, snapshot, ?_, splitAccesses, ?_⟩
    · intro name member
      obtain ⟨e, inPrefix, binds⟩ := List.mem_flatMap.mp member
      exact lookup name (List.mem_flatMap.mpr ⟨e, boundary.1.subset inPrefix, binds⟩)
    · intro e post events
      refine ⟨formations e post events, ?_, ?_⟩
      · intro last
        subst post
        exact lastState e events
      · intro p dest pop
        subst e
        exact takes pre s prior boundary p dest post events
  · intro x
    obtain ⟨decomposition, positionFacts⟩ := accessPositions x
    refine ⟨decomposition, ?_⟩
    intro pre e sa matches
    obtain ⟨snapshot, accessMatches, accessHeld, operand⟩ := positionFacts pre e sa matches
    obtain ⟨entryTargets, wellFormed⟩ := accessReferences x
    exact ⟨snapshot, accessMatches, accessHeld, operand, entryTargets, wellFormed, accessComparisons x⟩

end Kernel
