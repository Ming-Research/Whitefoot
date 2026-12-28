import Whitefoot.OwnProofs.Aliasing
import Whitefoot.OwnProofs.CountedRuns
import Whitefoot.OwnProofs.Cover
import Whitefoot.OwnProofs.HandlesAtEnd
import Whitefoot.OwnProofs.OccupiedReleases
import Whitefoot.OwnProofs.OccupiedSlots
import Whitefoot.OwnProofs.Overlap
import Whitefoot.OwnProofs.RangeLength
import Whitefoot.OwnProofs.Resolution
import Whitefoot.OwnProofs.RowStops

/-!
# The statements of part L4 about the machine's own runs

The invariants are proved over a run that gives its own steps (`SeqRun`,
`Runs.lean`). Here an execution of the machine is such a run (`Realized.run`),
what is asked of the code and of the run is the same of both, and the
statements of `OwnStatements.lean` and `StopStatements.lean` follow.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L4's relation and part L1's machine.
-/

namespace Kernel

namespace Realized

section
variable {C P Ty : Type} [Code C P]

/-- The execution as a run whose steps are the machine's. -/
def run (R : Realized C P Ty) : SeqRun C P Ty :=
  { R with order := .machine, idle := fun _ => false, moving := fun _ => false, Goes := fun m src m' => stepAt R.code R.env m src = some m' }

theorem run_passes {R : Realized C P Ty} {a b : Machine P} : R.run.Passes a b ↔ Reaches R.code R.env a b := by
  constructor
  · intro path
    change StepPath R.run.Goes a b at path
    induction path with
    | refl => exact .refl _
    | step _ _ _ src first _ ih => exact .step _ _ _ src first ih
  · intro path
    show StepPath R.run.Goes a b
    induction path with
    | refl => exact .refl _
    | step _ _ _ src first _ ih => exact .step _ _ _ src first ih

theorem run_passesAbove {R : Realized C P Ty} {s : StrandId} {d : Nat} {a b : Machine P} :
    R.run.PassesAbove s d a b ↔ ReachesAbove R.code R.env s d a b := by
  constructor
  · intro path
    change PathAbove R.run.Goes s d a b at path
    induction path with
    | refl => exact .refl _
    | step _ _ _ src first deep _ ih => exact .step _ _ _ src first deep ih
  · intro path
    show PathAbove R.run.Goes s d a b
    induction path with
    | refl => exact .refl _
    | step _ _ _ src first deep _ ih => exact .step _ _ _ src first deep ih

/-- Each machine of an execution is one of its own. -/
theorem run_calm {R : Realized C P Ty} {m : Machine P} : R.run.Calm m := fun _ _ _ _ _ => rfl

theorem run_at {R : Realized C P Ty} {m : Machine P} :
    R.run.At m ↔ Reaches R.code R.env (Machine.start R.code) m :=
  ⟨fun h => run_passes.mp h.2, fun h => ⟨⟨⟨⟨fun _ _ _ lt _ => lt⟩, ⟨fun _ _ no => (by cases no), fun _ no => (by cases no), rfl,
      fun _ no => (by cases no)⟩,
      fun _ _ _ _ _ _ _ _ _ _ _ _ same _ _ _ _ _ _ => same⟩, fun _ _ => ⟨⟨fun _ _ => rfl, .inl run_calm⟩, fun _ _ goes => .honest goes⟩⟩, run_passes.mpr h⟩⟩

private theorem at_eq (R : Realized C P Ty) : R.run.At = Reaches R.code R.env (Machine.start R.code) :=
  funext fun _ => propext run_at

private theorem passes_eq (R : Realized C P Ty) : R.run.Passes = Reaches R.code R.env :=
  funext fun _ => funext fun _ => propext run_passes

theorem run_running {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} :
    R.run.Running m s st f ↔ RunningFrame R.code R.env m s st f :=
  and_congr ((and_iff_left ⟨rfl, run_calm⟩).trans run_at) Iff.rfl

private theorem running_eq (R : Realized C P Ty) : R.run.Running = RunningFrame R.code R.env :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ => propext run_running

variable [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

/-- A step of the execution goes from a machine of its own to another. -/
theorem run_capturesKept : R.run.capturesKept ↔ CapturesKept R.code R.env R.tc R.pr R.prog R.nodeOf R.val := by
  unfold SeqRun.capturesKept
  rw [at_eq]
  have moves : ∀ (n n' : Machine P) src t st, ¬ R.run.Stays n n' src t st := fun _ _ _ _ _ stays =>
    stays.1 ⟨run_calm, run_calm⟩
  simp only [moves, false_and, false_or]
  exact Iff.rfl

theorem run_realizes : R.run.realizes ↔ RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val := by
  unfold SeqRun.realizes SeqRun.creationsWalk SeqRun.hostValuesFit
  rw [running_eq, run_capturesKept]
  exact Iff.rfl

omit [DecidableEq Ty] in
/-- What the relation says of the objects the execution creates. -/
theorem run_creationsWalk :
    R.run.creationsWalk ↔ CreationsWalkTheirType R.code R.env R.tc R.prog R.nodeOf := by
  unfold SeqRun.creationsWalk
  rw [running_eq]
  exact Iff.rfl

omit [DecidableEq Ty] in
theorem run_provesHolds : R.run.provesHolds ↔ FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val := by
  unfold SeqRun.provesHolds
  rw [running_eq]
  exact Iff.rfl

omit [DecidableEq Ty] in
theorem run_createdAs {o : ObjId} {t : Ty} :
    R.run.CreatedAs m o t ↔ Kernel.CreatedAs R.code R.env R.prog R.nodeOf m o t := by
  unfold SeqRun.CreatedAs
  rw [running_eq, passes_eq]
  exact Iff.rfl

theorem run_statesFit :
    R.run.StatesFitAt m ↔ Kernel.StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf m :=
  ⟨fun h => ⟨fun live => h.guardFit live run_calm, fun s st f fn j run => h.openFit s st f fn j (run_running.mpr run),
      fun live => h.closeFit live run_calm⟩,
    fun h => ⟨fun live _ => h.guardFit live, fun s st f fn j run => h.openFit s st f fn j (run_running.mp run),
      fun live _ => h.closeFit live⟩⟩

theorem run_contentsFit :
    R.run.ContentsFit m ↔ Kernel.ContentsFit R.code R.env R.tc R.pr R.prog R.nodeOf m := by
  constructor
  · intro h
    refine ⟨run_statesFit.mp h.toStatesFitAt, fun live st mem f after os begins o ho => ?_⟩
    have here := h.beginType live run_calm st mem f after os begins o ho
    exact ⟨here.1, fun t made => here.2 t (run_createdAs.mpr made)⟩
  · intro h
    refine ⟨run_statesFit.mpr h.toStatesFit, fun live _ st mem f after os begins o ho => ?_⟩
    have here := h.beginType live st mem f after os begins o ho
    exact ⟨here.1, fun t made => here.2 t (run_createdAs.mp made)⟩

theorem run_outsideState :
    R.run.outsideState m ↔ Kernel.OutsideState R.code R.env R.tc R.pr R.prog R.nodeOf m := by
  unfold SeqRun.outsideState
  rw [running_eq]
  exact Iff.rfl

theorem run_machineFacts :
    R.run.MachineFacts m ↔ Kernel.MachineFacts R.code R.env R.tc R.pr R.prog R.nodeOf m :=
  ⟨fun h => ⟨h.statementsLive, run_outsideState.mp h.outsideState, run_contentsFit.mp h.contents,
      fun s st f fn j run => h.namesAlike s st f fn j (run_running.mpr run)⟩,
    fun h => ⟨h.statementsLive, run_outsideState.mpr h.outsideState, run_contentsFit.mpr h.contents,
      fun s st f fn j run => h.namesAlike s st f fn j (run_running.mp run)⟩⟩

theorem run_passedFacts :
    R.run.passedFacts m ↔ PassedFacts R.code R.env R.tc R.pr R.prog R.nodeOf m :=
  ⟨fun h m₀ reach path => run_machineFacts.mp (h m₀ (run_at.mpr reach) (run_passes.mpr path)),
    fun h m₀ reach path => run_machineFacts.mpr (h m₀ (run_at.mp reach) (run_passes.mp path))⟩

theorem run_premises : R.run.premises m ↔ R.premises m :=
  and_congr run_realizes (and_congr run_provesHolds (and_congr run_at (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl run_passedFacts)))))

theorem run_runs {st : Strand P} {f : Frame P} {fn j : Nat} : R.run.runs m st f fn j ↔ R.runs m st f fn j :=
  and_congr run_premises (and_congr (exists_congr fun _ => run_running) Iff.rfl)

theorem run_edgeInputs : R.run.EdgeInputs ↔ Kernel.EdgeInputs R := by
  refine and_congr Iff.rfl (forall_congr' fun m => forall_congr' fun st => forall_congr' fun f =>
    forall_congr' fun fn => forall_congr' fun j => ?_)
  exact ⟨fun h runs => h (run_runs.mpr runs), fun h runs => h (run_runs.mp runs)⟩

theorem run_rowsKeepHandles : R.run.RowsKeepHandles ↔ Kernel.RowsKeepHandles R := by
  unfold SeqRun.RowsKeepHandles
  rw [running_eq]
  exact Iff.rfl

theorem run_rowsKeepHandleTypes : R.run.RowsKeepHandleTypes ↔ Kernel.RowsKeepHandleTypes R := by
  unfold SeqRun.RowsKeepHandleTypes
  rw [running_eq]
  exact Iff.rfl

omit [DecidableEq Ty] in
theorem run_hostValues : R.run.HostValuesHoldNoHandle ↔ Kernel.HostValuesHoldNoHandle R := by
  unfold SeqRun.HostValuesHoldNoHandle
  rw [running_eq]
  exact Iff.rfl

theorem run_exits : R.run.ExitsWalkTheirType ↔ Kernel.ExitsWalkTheirType R := by
  unfold SeqRun.ExitsWalkTheirType
  rw [running_eq]
  exact Iff.rfl

omit [DecidableEq Ty] in
theorem run_starts : R.run.StartsWalkTheirType ↔ Kernel.StartsWalkTheirType R := by
  unfold SeqRun.StartsWalkTheirType
  rw [running_eq]
  exact Iff.rfl

omit [DecidableEq Ty] in
theorem run_copies : R.run.ReturnedCopiesOwnNothing ↔ Kernel.ReturnedCopiesOwnNothing R := by
  unfold SeqRun.ReturnedCopiesOwnNothing
  rw [running_eq]
  exact Iff.rfl

theorem run_attempts : R.run.RowsAttemptTheirNode ↔ Kernel.RowsAttemptTheirNode R := by
  unfold SeqRun.RowsAttemptTheirNode
  rw [running_eq]
  exact Iff.rfl

theorem run_headers : R.run.HeadersMatchTheirStatements ↔ Kernel.HeadersMatchTheirStatements R := by
  unfold SeqRun.HeadersMatchTheirStatements
  rw [at_eq]
  exact ⟨fun h m s st f callers o hd seen next fn j c a node reach => h m s st f callers o hd seen next fn j c a node
      reach run_calm,
    fun h m s st f callers o hd seen next fn j c a node reach _ => h m s st f callers o hd seen next fn j c a node
      reach⟩

theorem run_stateContents : R.run.StateContentsFit ↔ Kernel.StateContentsFit R :=
  ⟨fun h m reach => run_statesFit.mp (h m (run_at.mpr reach)),
    fun h m reach => run_statesFit.mpr (h m (run_at.mp reach))⟩

theorem run_ownersReleased : R.run.OwnersReleasedAtRows m ↔ R.OwnersReleasedAtRows m := by
  refine forall_congr' fun st => forall_congr' fun f => forall_congr' fun fn => forall_congr' fun j => ?_
  exact ⟨fun h runs => h (run_runs.mpr runs), fun h runs => h (run_runs.mp runs)⟩

end
end Realized

open Realized

/-! ## The statements of chapter 7 over a run

Each follows from the agreement of the frames, which `returnAgrees` closes. -/

namespace SeqRun

private theorem framesAgree : FramesAgree := framesAgree_of_agreeing returnAgrees

theorem consumedNotReused : ConsumedNotReused := consumedNotReused_of_framesAgree framesAgree

theorem headerSummaryCovers : HeaderSummaryCovers := headerSummaryCovers_of_framesAgree framesAgree

theorem noHoleObserved : NoHoleObserved := noHoleObserved_of_framesAgree framesAgree firstEventReady

theorem releaseFixedPerEdge : ReleaseFixedPerEdge :=
  releaseFixedPerEdge_of_parts distinctReleases (occupiedReleases_of_framesAgree framesAgree)

theorem releasedExactlyOnce : ReleasedExactlyOnce := fun _ _ _ _ _ R m =>
  releasedExactlyOnce_of_obligations SeqRun.machinesWellFormed
    (rowEventsAgree_of_shared rowEventsAgreeShared fun _ _ _ _ _ R => allAgree_of_agreeing returnAgrees R)
    edgeKeepsAgreement R (allAgree_of_agreeing returnAgrees R) m

theorem resolveAgreesWithConcretize : ResolveAgreesWithConcretize :=
  resolveAgreesWithConcretize_of_framesAgree framesAgree

theorem staticValidityIsRefValid : StaticValidityIsRefValid :=
  staticValidityIsRefValid_of_framesAgree framesAgree

theorem validReferenceExists : ValidReferenceExists := validReferenceExists_of_framesAgree framesAgree

end SeqRun

/-! ## The statements of chapter 7 -/

theorem overlapSound : OverlapSound :=
  fun C P Ty _ _ R m st f fn j runs => SeqRun.overlapSound C P Ty R.run m st f fn j (run_runs.mpr runs)

theorem sameOrDisjointSound : SameOrDisjointSound :=
  fun C P Ty _ _ R m st f fn j runs => SeqRun.sameOrDisjointSound C P Ty R.run m st f fn j (run_runs.mpr runs)

theorem effectCover : EffectCover :=
  fun C P Ty _ _ R m st f fn j b runs => SeqRun.effectCover C P Ty R.run m st f fn j b (run_runs.mpr runs)

theorem rangeLenIsDifference : RangeLenIsDifference :=
  fun C P Ty _ _ R m st f fn j runs => SeqRun.rangeLenIsDifference C P Ty R.run m st f fn j (run_runs.mpr runs)

theorem noReferenceInValues : NoReferenceInValues :=
  fun C P Ty _ _ R m st f fn j runs => SeqRun.noReferenceInValues C P Ty R.run m st f fn j (run_runs.mpr runs)

theorem releaseWalkOrder : ReleaseWalkOrder := fun C P Ty _ _ R m premises =>
  have both := SeqRun.releaseWalkOrder C P Ty R.run m (run_premises.mpr premises)
  ⟨both.1, fun st f fn j runs => both.2 st f fn j (run_runs.mpr runs)⟩

theorem callAliasing : CallAliasing :=
  fun C P Ty _ _ R m₀ m₁ m s st₀ st g₀ f fn' j' fn j store₀ evs₀ entry resume args dests b' node' e callee writes
      run₀ point₀ row body atNode last called step path runs run =>
    SeqRun.callAliasing C P Ty R.run m₀ m₁ m s st₀ st g₀ f fn' j' fn j store₀ evs₀ entry resume args dests b' node'
      e callee writes (run_running.mpr run₀) point₀ row body atNode last called step (run_passesAbove.mpr path)
      (run_runs.mpr runs) (run_running.mpr run)

theorem staticValidityIsRefValid : StaticValidityIsRefValid :=
  fun C P Ty _ _ R m st f fn j runs =>
    SeqRun.staticValidityIsRefValid C P Ty R.run m st f fn j (run_runs.mpr runs)

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}

/-- `SeqRun.reached_of_realizes` at the machines an execution reaches. -/
theorem reached_of_realizes (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : Reaches R.code R.env (Machine.start R.code) m) :
    R.run.Reached m ∧ BeginsUnheld R.run m ∧ R.run.AgreedRun m ∧ HandlesCountedIn m :=
  SeqRun.reached_of_realizes (R := R.run) (run_realizes.mpr real) (run_provesHolds.mpr holds) constants
    (run_rowsKeepHandles.mpr keeps) (run_hostValues.mpr bare) (run_exits.mpr exits) (run_starts.mpr starts) waiting
    (run_stateContents.mpr contents) (run_rowsKeepHandleTypes.mpr rows) plain m (run_at.mpr reach)

/-- The objects atomic statements hold or have begun on live at every machine
of such a run. -/
theorem statementObjectsLive_of_realizes (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    StatementObjectsLive (P := P) R.code R.env :=
  fun m reach =>
    (reached_of_realizes real holds constants keeps bare exits starts waiting contents rows plain m reach).1.statementsLive

/-- The premises of the statements about runs, at a machine of such a run
whose trace has no race. -/
theorem premises_of_realizes (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : FrameAnswersThroughout R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (m : Machine P) (reach : Reaches R.code R.env (Machine.start R.code) m) (clean : ¬ Race m.trace) :
    R.premises m :=
  run_premises.mp (SeqRun.premises_of_realizes (R := R.run) (run_realizes.mpr real) (run_provesHolds.mpr holds)
    constants (run_rowsKeepHandles.mpr keeps) (run_hostValues.mpr bare) (run_exits.mpr exits)
    (run_starts.mpr starts) waiting (run_stateContents.mpr contents) (run_rowsKeepHandleTypes.mpr rows) plain m
    (run_at.mpr reach) clean)

end

/-! ## The stops of chapter 7 -/

theorem rowStopsExcluded : RowStopsExcluded :=
  fun C P Ty _ _ R m s why premises attempt headers named states =>
    SeqRun.rowStopsExcluded C P Ty R.run m s why (run_premises.mpr premises) (run_attempts.mpr attempt)
      (run_headers.mpr headers) named states

theorem handleStopsExcluded : HandleStopsExcluded :=
  fun C P Ty _ _ R m s why premises keep quiet walks starts =>
    SeqRun.handleStopsExcluded C P Ty R.run m s why (run_premises.mpr premises) (run_rowsKeepHandles.mpr keep)
      (run_hostValues.mpr quiet) (run_exits.mpr walks) (run_starts.mpr starts)

theorem releaseStopsExcluded : ReleaseStopsExcluded :=
  fun C P Ty _ _ R m s why premises attempt headers states results keep quiet walks starts edges owners copies =>
    SeqRun.releaseStopsExcluded C P Ty R.run m s why (run_premises.mpr premises) (run_attempts.mpr attempt)
      (run_headers.mpr headers) states results (run_rowsKeepHandles.mpr keep) (run_hostValues.mpr quiet)
      (run_exits.mpr walks) (run_starts.mpr starts) (run_edgeInputs.mpr edges) owners (run_copies.mpr copies)

theorem hostStopsExcluded : HostStopsExcluded :=
  fun C P Ty _ _ R m s premises headers states =>
    SeqRun.hostStopsExcluded C P Ty R.run m s (run_premises.mpr premises) (run_headers.mpr headers) states

theorem unadmittedStopsExcluded : UnadmittedStopsExcluded :=
  fun C P Ty _ _ R m s why premises =>
    SeqRun.unadmittedStopsExcluded C P Ty R.run m s why (run_premises.mpr premises)

/-- No strand is stuck for an ownership reason through the first taken launch. -/
theorem ownershipStepsProgress : OwnershipStepsProgress :=
  fun C P Ty _ _ R real holds consts free attempt headers named states results keep quiet walks starts
      edges owners copies waiting contents rows plain m s why path _noneTaken =>
    SeqRun.ownershipStepsProgress C P Ty R.run (run_realizes.mpr real) (run_provesHolds.mpr holds) consts
      (fun m reach => free m (run_at.mp reach)) (run_attempts.mpr attempt) (run_headers.mpr headers) named
      states results (run_rowsKeepHandles.mpr keep) (run_hostValues.mpr quiet) (run_exits.mpr walks)
      (run_starts.mpr starts) (run_edgeInputs.mpr edges) owners (run_copies.mpr copies) waiting
      (run_stateContents.mpr contents) (run_rowsKeepHandleTypes.mpr rows) plain m s why (run_at.mpr path)

end Kernel
