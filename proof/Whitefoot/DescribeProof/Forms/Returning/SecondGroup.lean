module

public import Whitefoot.DescribeProof.Forms.Returning.SecondMatch
public import Whitefoot.DescribeProof.Forms.TakingGroup

/-!
# Taking rows after a partial move (#2124)

The same description supplies the reads of rewritten places and the
assignment target after an in-place call. List stages have their own
points, handled by the taking group outside this case.
-/

@[expose] public section


namespace Kernel

open DescribeProof FormsProof

/-- Discharge the phase-11 component of the taking group. The stopped
argument proof already uses the proved borrow result. -/
theorem second_rows_reach_edges (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (placeReads : FoundPlacesRead) (placeForms : FoundPlacesForm) (targets : InPlaceTargetsReachSites) :
    SecondRowsReachEdges := by
  intro _ covered formed typed ways references referents known alike keys writes expressions others R w permits
    src env start received premises free m prior so
  have H := CallTaken.Known.of_walks places forms entries selections whole covered formed typed ways references referents known alike
    keys writes others premises free so
  have near := placeReads covered formed typed ways references referents known alike keys writes expressions others
    R w permits src env start received premises free m prior so
  have made := placeForms covered formed typed ways references referents known alike keys writes expressions others
    R w permits src env start received premises free m prior so
  have stops := targets covered formed typed ways references referents known alike keys writes expressions others
    R w permits src env start received premises free m prior so
  have evals := expressions covered formed typed ways references referents known alike keys writes others R w permits
    src env start received premises free m prior so
  have kept := others covered formed R w permits src env start received premises free m prior so
  refine second_group H kept stops ?_
  intro now s f strand fn s0 st0 inputs h
  exact h.second_ordinary H kept evals near made now

/-- Supply both the borrow theorem and the second rows to the group proof. -/
theorem taking_with_second_rows (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (placeReads : FoundPlacesRead) (placeForms : FoundPlacesForm) (targets : InPlaceTargetsReachSites) :
    TakingFormsReachEdges :=
  taking_forms_reach_edges argumentBorrowsPresent
    (second_rows_reach_edges places forms entries selections whole placeReads placeForms targets)
    places forms entries selections whole placeReads placeForms targets

#print axioms second_rows_reach_edges
#print axioms taking_with_second_rows

end Kernel
