import Whitefoot.ClauseReadStatements
import Whitefoot.EntryReturnStatements
import Whitefoot.RowActsStatements
import Whitefoot.DescribeProof.ClauseReads.Entry
import Whitefoot.DescribeProof.ClauseReads.PassedTyped
import Whitefoot.ConcurrencyProof.StepReasons
import Whitefoot.DescribeProof.CallerRecords
import Whitefoot.SafetyProof

/-!
# The parts give the statements about rows and reads (part L8)

`RowTakesActs` from the parts `RowActsStatements.lean` states,
`ClauseReadsAvailable` from those of `ClauseReadStatements.lean` and what a
return's clauses read (`returnsReadThere` and `SuppliedReturnsReadThere`), and
`FormsTakeActs` from the step of a row and the way from it to the next arrival.
-/

namespace Kernel

theorem rowTakesActs_of_parts (ways : WaysKept) (references : ReferencesSelect) (referents : ReferentsTyped)
    (alike : ReferentsLedAlike) (known : ReferentsKnown) (keys : RootKeysKept) (frames : FramesAgree)
    (reach : ParametersReachStorage) (led : WrittenPlacesLed)
    (writes : WritesTakeActs) (expressions : ExpressionsTakeActs) (started : StartedCallsPrecede) (parts : HeaderPartsFollow)
    (forms : FormsTakeActs) : RowTakesActs := by
  intro covered formed typed others R w permits src env start received h free m prior so
  have ways := ways covered formed typed
  have writes := writes covered formed ways references others frames reach led
  have keys := keys covered formed typed ways references known
  exact {
    toFormsTake :=
      forms covered formed typed ways references referents alike keys writes expressions others started parts R w permits
        src env start received h free m prior so
    calls :=
      (expressions covered formed typed ways references referents alike keys writes others R w permits src env start
        received h free m prior so).calls }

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

/-- Each step is of the group of its row's point, and a stop for an
operation's domain is a row's or a guard's (`StepReasons.stop_operations`). -/
theorem formsReachEdges_of_groups (plain : PlainFormsReachEdges) (taking : TakingFormsReachEdges)
    (sharing : SharingFormsReachEdges) (returning : ReturningFormsReachEdges) : FormsReachEdges := by
  intro covered formed typed ways references referents alike keys writes expressions others R w permits
    src env start received h free m prior so
  have each : ∀ group, GroupTakesEdges group R src env start m prior := fun group => by
    have of : GroupReachesEdges group := by
      cases group
      · exact plain
      · exact taking
      · exact sharing
      · exact returning
    exact of covered formed typed ways references referents alike keys writes expressions others R w permits
      src env start received h free m prior so
  exact {
    goes := fun described s f ready source => (each _).goes described s f ready source rfl
    enters := (each .sharing).enters rfl
    ends := fun described s f st ready source => (each _).ends described s f st ready source rfl
    stops := fun described s why source stop owner => by
      rcases StepReasons.stop_operations stop owner with
        ⟨f, st, ready, at_, row⟩ | ⟨st, o, header, seen, next, at_, active, owes, mode, _, test⟩
      · obtain ⟨_, t, found, _, _, _, rest, frames⟩ := id ready
        exact (each _).stops described s f st why ready (source t f rest found frames) rfl at_ row owner
      · have owned := (DescribeProof.Others.owned_reached h free (DescribeProof.newest_reached so.execution)).1
        have shape := reached_strands owned.1 owned.2.2.1
        rw [shape.held_alone at_ mode] at test
        exact (each .sharing).guards rfl described s st o header seen next why at_ active owes mode test owner }

theorem formsTakeActs_of_halves (steps : FormsReachEdges) (arrivals : EdgesReachArrivals) : FormsTakeActs := by
  intro covered formed typed ways references referents alike keys writes expressions others started parts R w permits
    src env start received h free m prior so
  have step :=
    steps covered formed typed ways references referents alike keys writes expressions others R w permits
      src env start received h free m prior so
  exact {
    arrives := arrivals covered formed typed ways references referents alike keys writes expressions others started parts steps R w permits
      src env start received h free m prior so
    ends := step.ends
    stops := step.stops }

end Kernel
