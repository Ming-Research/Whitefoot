import Whitefoot.ClauseReadStatements
import Whitefoot.RowActsStatements
import Whitefoot.DescribeProof.ClauseReads.Entry
import Whitefoot.DescribeProof.ClauseReads.PassedTyped

/-!
# The parts give the statements about rows and reads (part L8)

`RowTakesActs` from the parts `RowActsStatements.lean` states,
`ClauseReadsAvailable` from those of `ClauseReadStatements.lean` and what a
return's clauses read (`returnsReadThere`), and
`FormsTakeActs` from the step of a row and the way from it to the next arrival.
-/

namespace Kernel

theorem rowTakesActs_of_parts (references : ReferencesSelect) (writes : WritesTakeActs)
    (expressions : ExpressionsTakeActs) (forms : FormsTakeActs) : RowTakesActs := by
  intro covered formed typed others R w permits src env start received h free m prior so
  exact {
    toFormsTake := forms covered formed typed references writes expressions others R w permits src env start received h free m prior so
    calls := (expressions covered formed typed references writes others R w permits src env start received h free m prior so).calls }

theorem clauseReadsAvailable_of_parts (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (joins : JoinsAndHeaders) (references : ReferencesSelect) (calls : CallsKeepReads)
    (roots : InvariantRootsLive) (invariants : InvariantsReadThere) : ClauseReadsAvailable := by
  intro covered formed R w permits src env start received h free m prior so
  exact {
    toEntryReads := ⟨fun _ _ _ _ _ here formed same meets _ =>
      ClauseReads.reads_at_entry h.reads h.laws so.execution (h.ownership.counted free) here formed same meets⟩
    toReturnReads := returnsReadThere covered formed typed others rows R w permits src env start received h free m prior so
    toInvariantReads :=
      invariants covered formed typed others rows joins references calls roots R w permits src env start received h free m prior so }

theorem formsTakeActs_of_halves (steps : FormsReachEdges) (arrivals : EdgesReachArrivals) : FormsTakeActs := by
  intro covered formed typed references writes expressions others R w permits src env start received h free m prior so
  have step := steps covered formed typed references writes expressions others R w permits src env start received h free m prior so
  exact {
    arrives := arrivals covered formed typed references writes expressions others steps R w permits src env start received h
      free m prior so
    ends := step.ends
    stops := step.stops }

end Kernel
