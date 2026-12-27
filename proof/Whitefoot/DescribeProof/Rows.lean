import Whitefoot.ClauseReadStatements
import Whitefoot.EntryReturnStatements
import Whitefoot.RowActsStatements
import Whitefoot.DescribeProof.ClauseReads.Entry
import Whitefoot.DescribeProof.ClauseReads.PassedTyped

/-!
# The parts give the statements about rows and reads (part L8)

`RowTakesActs` from the parts `RowActsStatements.lean` states,
`ClauseReadsAvailable` from those of `ClauseReadStatements.lean` and what a
return's clauses read (`returnsReadThere` and `SuppliedReturnsReadThere`), and
`FormsTakeActs` from the step of a row and the way from it to the next arrival.
-/

namespace Kernel

theorem rowTakesActs_of_parts (ways : WaysKept) (references : ReferencesSelect) (referents : ReferentsTyped)
    (known : ReferentsKnown) (alike : ReferentsLedAlike) (frames : FramesAgree)
    (reach : ParametersReachStorage) (led : WrittenPlacesLed)
    (writes : WritesTakeActs) (expressions : ExpressionsTakeActs) (forms : FormsTakeActs) : RowTakesActs := by
  intro covered formed typed others R w permits src env start received h free m prior so
  have ways := ways covered formed typed
  have writes := writes covered formed ways references others frames reach led
  exact {
    toFormsTake :=
      forms covered formed typed ways references referents known alike writes expressions others R w permits src env start received h
        free m prior so
    calls :=
      (expressions covered formed typed ways references referents known alike writes others R w permits src env start received h
        free m prior so).calls }

theorem clauseReadsAvailable_of_parts (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (joins : JoinsAndHeaders) (ways : WaysKept) (references : ReferencesSelect) (referents : ReferentsTyped)
    (calls : CallsKeepReads) (roots : InvariantRootsLive) (invariants : InvariantsReadThere)
    (passes : RowsPassArguments) (apart : EntryArgumentsApart) (entered : SuppliedEntriesMeet)
    (supplied : SuppliedReturnsReadThere) : ClauseReadsAvailable := by
  intro covered formed R w permits src env start received h free m prior so
  exact {
    toEntryReads := ⟨fun _ _ _ _ _ here formed same meets _ =>
      ClauseReads.reads_at_entry h.reads h.laws so.execution (h.ownership.counted free) here formed same meets⟩
    -- A callee is a function of the source, or one its declaration alone speaks of.
    returns := by
      intro s act made earlier g strand store events c row q before after info st a1 a2 inputs args params result v into
        state traced _
      cases declared : R.declaration src info.callee with
      | none =>
        exact (returnsReadThere covered formed typed others rows R w permits src env start received h free m prior so).returns s
          act made earlier g strand store events c row q before after info st a1 a2 inputs args params result v into state
          traced declared
      | some _ =>
        exact (supplied passes apart entered covered formed typed others rows (ways covered formed typed) references R w
          permits src env start received h free m prior so).returns s act made earlier g strand store events c row q before after info st a1 a2 inputs args
          params result v into state traced (Option.isSome_iff_exists.2 ⟨_, declared⟩)
    toInvariantReads :=
      invariants covered formed typed others rows joins (ways covered formed typed) references referents calls roots R w
        permits src env start received h free m prior so }

theorem formsTakeActs_of_halves (steps : FormsReachEdges) (arrivals : EdgesReachArrivals) : FormsTakeActs := by
  intro covered formed typed ways references referents known alike writes expressions others R w permits src env start received h free
    m prior so
  have step :=
    steps covered formed typed ways references referents known alike writes expressions others R w permits src env start received h
      free m prior so
  exact {
    arrives := arrivals covered formed typed ways references referents known alike writes expressions others steps R w permits
      src env start received h free m prior so
    ends := step.ends
    stops := step.stops }

end Kernel
