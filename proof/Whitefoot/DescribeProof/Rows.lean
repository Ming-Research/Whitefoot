import Whitefoot.RowActsStatements

/-!
# The parts give that a row takes the acts of its edge (part L8)

`RowTakesActs` and `ClauseReadsAvailable` from the parts
`RowActsStatements.lean` states, and `FormsTakeActs` from the step of a row and
the way from it to the next arrival.
-/

namespace Kernel

theorem rowTakesActs_of_parts (references : ReferencesSelect) (writes : WritesTakeActs)
    (expressions : ExpressionsTakeActs) (forms : FormsTakeActs) : RowTakesActs := by
  intro covered formed typed others R w permits src env start received h free m prior so
  exact {
    toFormsTake := forms covered formed typed references writes expressions others R w permits src env start received h free m prior so
    calls := (expressions covered formed typed references writes others R w permits src env start received h free m prior so).calls }

theorem formsTakeActs_of_halves (steps : FormsReachEdges) (arrivals : EdgesReachArrivals) : FormsTakeActs := by
  intro covered formed typed references writes expressions others R w permits src env start received h free m prior so
  have step := steps covered formed typed references writes expressions others R w permits src env start received h free m prior so
  exact {
    arrives := arrivals covered formed typed references writes expressions others steps R w permits src env start received h
      free m prior so
    ends := step.ends
    stops := step.stops }

theorem clauseReadsAvailable_of_parts (references : ReferencesSelect) (reads : SelectedReadsAvailable) :
    ClauseReadsAvailable :=
  reads references

end Kernel
