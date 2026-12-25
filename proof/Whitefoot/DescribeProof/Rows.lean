import Whitefoot.ClauseReadStatements
import Whitefoot.RowActsStatements
import Whitefoot.DescribeProof.ClauseReads.Entry

/-!
# The parts give two of the statements about rows (part L8)

`RowTakesActs` from the parts `RowActsStatements.lean` states, and
`ClauseReadsAvailable` from those of `ClauseReadStatements.lean`.
-/

namespace Kernel

theorem rowTakesActs_of_parts (references : ReferencesSelect) (writes : WritesTakeActs)
    (expressions : ExpressionsTakeActs) (forms : FormsTakeActs) : RowTakesActs := by
  intro covered formed others R w permits src env h free m prior so
  exact {
    toFormsTake := forms covered formed references writes expressions others R w permits src env h free m prior so
    calls := (expressions covered formed references writes others R w permits src env h free m prior so).calls }

theorem clauseReadsAvailable_of_parts (others : OthersAndAtomic) (rows : RowTakesActs) (joins : JoinsAndHeaders)
    (references : ReferencesSelect) (roots : InvariantRootsLive) (invariants : InvariantsReadThere)
    (returns : ReturnsReadThere) : ClauseReadsAvailable := by
  intro covered formed R w permits src env h free m prior so
  exact {
    toEntryReads := ⟨fun _ _ _ _ _ here formed same meets _ =>
      ClauseReads.reads_at_entry h.reads h.laws so.execution (h.ownership.counted free) here formed same meets⟩
    toReturnReads := returns covered formed others rows R w permits src env h free m prior so
    toInvariantReads :=
      invariants covered formed others rows joins references roots R w permits src env h free m prior so }

end Kernel
