import Whitefoot.RowActsStatements

/-!
# The parts give that a row takes the acts of its edge (part L8)

`RowTakesActs` and `ClauseReadsAvailable` from the parts
`RowActsStatements.lean` states.
-/

namespace Kernel

theorem rowTakesActs_of_parts (references : ReferencesSelect) (writes : WritesTakeActs)
    (expressions : ExpressionsTakeActs) (forms : FormsTakeActs) : RowTakesActs := by
  intro covered formed others R w permits src env start received h free m prior so
  exact {
    toFormsTake := forms covered formed references writes expressions others R w permits src env start received h free m prior so
    calls := (expressions covered formed references writes others R w permits src env start received h free m prior so).calls }

theorem clauseReadsAvailable_of_parts (references : ReferencesSelect) (reads : SelectedReadsAvailable) :
    ClauseReadsAvailable :=
  reads references

end Kernel
