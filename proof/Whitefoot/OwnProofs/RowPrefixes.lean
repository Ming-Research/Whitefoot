module

public import Whitefoot.OwnProofs.RowPrefixPositions
public import Whitefoot.OwnProofs.RowPrefixBindings
public import Whitefoot.OwnProofs.RowPrefixReferences
public import Whitefoot.OwnProofs.RowPrefixWindows

@[expose] public section


namespace Kernel

/-- Each access of the execution has a static decomposition, and every matching
decomposition gives the facts in the store immediately before that access. -/
theorem rowPrefixCorrespondenceFromInput :
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (d : RowInput C P Ty),
    (∀ pre, pre <+: d.node.evs → ∃ s prior, d.boundary pre s prior) ∧
    (∀ pre s prior, d.boundary pre s prior → d.prefixFacts pre s prior) ∧
    (∀ x : RowAccess d.toRowRun, (∃ pre e sa, x.atEvent pre e sa) ∧
      ∀ pre e sa, x.atEvent pre e sa → x.factsAt sa) ∧
    RowComparisons d.context (d.R.val d.m d.f) d.m.store d.store d.f.act := by
  intro C P Ty _ _ d
  have sourceRecords := d.toRowRun.source_records
  obtain ⟨accessReferences, _⟩ := rowPrefixReferencesFromInput C P Ty d sourceRecords
  obtain ⟨takes, accessComparisons, finalComparison⟩ := rowPrefixWindowsFromInput C P Ty d
  refine ⟨d.toRowRun.boundary_exists, ?_, ?_, finalComparison⟩
  · intro pre s prior boundary
    obtain ⟨eventIndex, accessCount, input, snapshot, splitAccesses, lastState⟩ :=
      d.toRowRun.position_of_boundary pre s prior boundary
    refine ⟨eventIndex, accessCount, input, snapshot, ?_, splitAccesses, ?_⟩
    · intro name member
      obtain ⟨e, inPrefix, binds⟩ := List.mem_flatMap.mp member
      exact d.toRowRun.written_lookup (x := name) boundary (List.mem_flatMap.mpr ⟨e, boundary.1.subset inPrefix, binds⟩)
    · intro e post events
      refine ⟨d.toRowRun.formation_checked events boundary, ?_, ?_⟩
      · intro last
        subst post
        exact lastState e events
      · intro p dest pop
        subst e
        exact takes pre s prior boundary p dest post events
  · intro x
    obtain ⟨decomposition, positionFacts⟩ := x.positions
    refine ⟨decomposition, ?_⟩
    intro pre e sa atEvent
    obtain ⟨snapshot, matchedAccess, held, operand⟩ := positionFacts pre e sa atEvent
    obtain ⟨entryTargets, wellFormed⟩ := accessReferences x
    exact ⟨snapshot, matchedAccess, held, operand, entryTargets, wellFormed, accessComparisons x⟩

theorem rowPrefixCorrespondence : RowPrefixCorrespondence := by
  intro C P Ty _ _ d
  exact rowPrefixCorrespondenceFromInput C P Ty d.toInput

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A boundary either precedes the next access or already has the store
left by the row. In both cases compare against the same entry answers. -/
theorem RowInput.comparisonAt (d : RowInput C P Ty) {pre : List (Ev Ty)}
    {u : Store} {prior : List RowEvent} (cut : d.boundary pre u prior) :
    RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store u d.f.act ∧
      ∀ name, rootSel u d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
  have refs := rowPrefixReferencesFromInput C P Ty d d.toRowRun.source_records
  have windows := (rowPrefixWindowsFromInput C P Ty d).2
  have facts (now : Store)
      (roots : ∀ name, rootSel now d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name))
      (held : heldWellFormed now d.f.act = true)
      (compared : RowComparisons d.context (d.R.val d.m d.f) d.m.store now d.f.act) :
      RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store now d.f.act ∧
        ∀ name, rootSel now d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) := by
    refine ⟨?_, roots⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, law⟩ := d.reached.1
    exact ⟨law, held, d.answers _ _ _ _ _ d.running d.point _ (KeyVals.refl _), fun _ _ _ _ ha hx hy =>
      RowComparison.compared compared ha (hx.comparedAt roots) (hy.comparedAt roots)⟩
  obtain ⟨⟨tail, ht⟩, count, _, path, _⟩ := cut
  by_cases lt : (RowEvent.accesses prior).length < (RowEvent.accesses d.events).length
  · obtain ⟨x, hx⟩ := d.toRowRun.access_at _ lt
    rw [(RowPrefix.same_cut d.f.point path x.path hx.symm).1]
    exact facts _ (refs.1 x).1 (refs.1 x).2 (windows.1 x)
  · have le : (RowEvent.accesses prior).length ≤ (RowEvent.accesses d.events).length := by
      rw [count, d.toRowRun.access_count, ← ht, (d.toRowRun.capturePositions pre).2.2.2 tail,
        List.length_append]
      exact Nat.le_add_right _ _
    obtain ⟨_, _, _, last, _⟩ := d.finalBoundary
    rw [(RowPrefix.same_cut d.f.point path last (Nat.le_antisymm le (Nat.le_of_not_lt lt))).1]
    exact facts _ refs.2.1 refs.2.2 windows.2

theorem RowContext.comparisonAt (d : RowContext C P Ty) {pre : List (Ev Ty)}
    {u : Store} {prior : List RowEvent} (cut : d.boundary pre u prior) :
    RowComparison.Facts d.R.tc d.context.proves (d.R.val d.m d.f) d.m.store u d.f.act ∧
      ∀ name, rootSel u d.f.act (.refParam name) = rootSel d.m.store d.f.act (.refParam name) :=
  d.toInput.comparisonAt cut

end

end Kernel
