module

public import Whitefoot.ClauseReadStatements
public import Whitefoot.EntryReturnStatements
public import Whitefoot.RowActsStatements
public import Whitefoot.DescribeProof.ClauseReads.Entry
public import Whitefoot.ConcurrencyProof.StepReasons
public import Whitefoot.DescribeProof.CallerRecords
public import Whitefoot.SafetyProof
public import Whitefoot.DescribeProof.ClauseReads.PassedTyped

/-!
# The parts give the statements about rows and reads (part L8)

`RowTakesActs` from the parts `RowActsStatements.lean` states,
`ClauseReadsAvailable` from those of `ClauseReadStatements.lean` and what a
return's clauses read (`returnsReadThere` and `SuppliedReturnsReadThere`), and
`FormsTakeActs` from the step of a row and the way from it to the next arrival.
-/

@[expose] public section


namespace Kernel

theorem rowTakesActs_of_parts (ways : WaysKept) (references : ReferencesSelect) (referents : ReferentsTyped)
    (known : ReferentsKnown) (alike : ReferentsLedAlike) (keys : RootKeysKept) (frames : FramesAgree)
    (reach : ParametersReachStorage) (led : WrittenPlacesLed)
    (writes : WritesTakeActs) (expressions : ExpressionsTakeActs) (guarded : GuardedStatesTyped)
    (started : StartedCallsPrecede) (parts : HeaderPartsFollow)
    (forms : FormsTakeActs) : RowTakesActs := by
  intro covered formed typed others R w permits src env start received h free m prior so
  have ways := ways covered formed typed
  have writes := writes covered formed ways references others frames reach led
  have keys := keys covered formed typed ways references known
  exact {
    toFormsTake :=
      forms covered formed typed ways references referents known alike keys writes expressions others guarded started parts R w permits
        src env start received h free m prior so
    calls :=
      (expressions covered formed typed ways references referents known alike keys writes others R w permits src env start
        received h free m prior so).calls }

/-- Entry reads need counts only at machines of this execution. Dispatch
return reads by the callee's declaration at the same prefix. -/
theorem readsAtPrefix {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
    {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (ex : Execution (R.started src start received) env (m :: prior))
    (counted : ∀ n ∈ m :: prior, ∀ p h, n.store.get? p = some h → h.counted)
    (localReturns : ReturnReadsOf R src (fun callee => R.declaration src callee = none) m prior)
    (externalReturns : ReturnReadsOf R src (fun callee => (R.declaration src callee).isSome = true) m prior)
    (invariants : InvariantReads R src m prior) : ReadsThere R src m prior := by
  exact {
    toEntryReads := ⟨fun _ _ _ _ _ here formed same meets _ =>
      ClauseReads.reads_at_entry_prefix reads laws ex counted here formed same meets⟩
    -- A callee is a function of the source, or one its declaration alone speaks of.
    returns := by
      intro s act made earlier g strand store events c row q before after info st a1 a2 inputs args params result v into
        state traced _
      cases declared : R.declaration src info.callee with
      | none =>
        exact localReturns.returns s
          act made earlier g strand store events c row q before after info st a1 a2 inputs args params result v into state
          traced declared
      | some _ =>
        exact externalReturns.returns s act made earlier g strand store events c row q before after info st a1 a2 inputs args
          params result v into state traced (Option.isSome_iff_exists.2 ⟨_, declared⟩)
    toInvariantReads := invariants }

theorem clauseReadsAvailable_of_parts (typed : SourceRootsTyped) (others : OthersAndAtomic) (rows : RowTakesActs)
    (joins : JoinsAndHeaders) (ways : WaysKept) (references : ReferencesSelect) (referents : ReferentsTyped)
    (calls : CallsKeepReads) (roots : InvariantRootsLive) (invariants : InvariantsReadThere)
    (passes : RowsPassArguments) (apart : EntryArgumentsApart) (entered : SuppliedEntriesMeet)
    (supplied : SuppliedReturnsReadThere) : ClauseReadsAvailable := by
  intro covered formed R w permits src env start received h free m prior so
  exact readsAtPrefix h.reads h.laws so.execution
    (fun n hn => h.ownership.counted free n (ClauseReads.reaches_of_mem so.execution hn))
    (returnsReadThere covered formed typed others rows R w permits src env start received h free m prior so)
    (supplied passes apart entered covered formed typed others rows (ways covered formed typed) references R w
      permits src env start received h free m prior so).1
    (invariants covered formed typed others rows joins (ways covered formed typed) references referents calls roots R w
      permits src env start received h free m prior so)

/-- Each step is of the group of its row's point, and a stop for an
operation's domain is a row's or a guard's (`StepReasons.stop_operations`). -/
theorem formsReachEdges_of_groups (plain : PlainFormsReachEdges) (taking : TakingFormsReachEdges)
    (sharing : SharingFormsReachEdges) (returning : ReturningFormsReachEdges) : FormsReachEdges := by
  intro covered formed typed ways references referents known alike keys writes expressions others guarded R w permits
    src env start received h free m prior so
  have each : ∀ group, GroupTakesEdges group R src env start m prior := fun group => by
    have of : GroupReachesEdges group := by
      cases group
      · exact plain
      · exact taking
      · exact sharing guarded
      · exact returning
    exact of covered formed typed ways references referents known alike keys writes expressions others R w permits
      src env start received h free m prior so
  exact {
    goes := fun described s f ready source => (each _).goes described s f ready source rfl
    enters := (each .sharing).enters rfl
    ends := fun described s f st ready source => (each _).ends described s f st ready source rfl
    stops := fun described s why source stop owner => by
      rcases StepReasons.stop_operations stop owner with
        ⟨f, st, ready, at_, row⟩ | ⟨st, o, header, seen, next, at_, active, owes, mode, _, unheld, test⟩
      · obtain ⟨_, t, found, _, _, _, rest, frames⟩ := id ready
        exact (each _).stops described s f st why ready (source t f rest found frames) rfl at_ row owner
      · exact (each .sharing).guards rfl (Stops.stuck_at stop).1 described s st o header seen next why
          at_ active owes mode unheld test owner }

theorem formsTakeActs_of_halves (steps : FormsReachEdges) (arrivals : EdgesReachArrivals) : FormsTakeActs := by
  intro covered formed typed ways references referents known alike keys writes expressions others guarded started parts R w permits
    src env start received h free m prior so
  have step :=
    steps covered formed typed ways references referents known alike keys writes expressions others guarded R w permits
      src env start received h free m prior so
  exact {
    arrives := arrivals covered formed typed ways references referents known alike keys writes expressions others guarded started parts steps R w permits
      src env start received h free m prior so
    ends := step.ends
    stops := step.stops }

end Kernel
