import Whitefoot.SafetyProof.ReaderCalls
import Whitefoot.SafetyProof.SelectedMoments
import Whitefoot.SafetyProof.ReaderReturns
import Whitefoot.DescribeProof.StartsPrecede

/-! # The local description and the measured edges of a Reader arrival -/

namespace Kernel.JointInduction.ReaderCalls
open PrefixInduction ReadyArrivalsProof StateProof DescribeProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R} {permits : HostPermits}
  {track : ActId → FormalTracking} {m : Machine SourcePt} {xs : List (Machine SourcePt)}

/-- The stages that are available only after processing the running rows. -/
structure RowResults (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (xs : List (Machine SourcePt)) : Prop where
  steps : StepsTakeEdges R src env start m xs
  expressions : ExpressionsTake R src env start m xs
  rows : RowsTake R src env start m xs

/-- Local inputs shared with the description. No step coverage theorem
or description of this machine is used to obtain measured edges. -/
structure Transfers (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (track : ActId → FormalTracking) (m : Machine SourcePt) (xs : List (Machine SourcePt)) : Prop where
  support : EdgeSupport R src track m xs
  invariants : InvariantReads R src m xs
  entry : JoinsEnter R src m xs
  further : IterationKeeps R src m xs
  localReturns : ReturnReadsOf R src (fun callee => R.declaration src callee = none) m xs
  externalReturns : ReturnReadsOf R src (fun callee => (R.declaration src callee).isSome = true) m xs
  entries : EntryDescribed R src env start m xs
  store : ReturnKeepsStore R src env start m xs
  writesBefore : CallWriteApartBefore R src env start m xs
  writesAfter : CallWriteApartAfter R src env start m xs
  callee : CalleeGuarantees R src env start m xs
  delivery : Deliveries R src env start m xs
  inPlace : InPlaceCallDescribed R src env start m xs
  host : HostCallDescribed R src env start m xs

theorem Transfers.edges (t : Transfers R src env start track m xs)
    (plain : ∀ u ∈ m :: xs, u.CallsOrLaunch (R.code src)) :
    ViewedEdges R src track (Machine.asStatements (R.code src)) m xs := by
  unfold ViewedEdges
  rw [Machine.asStatements_callsOrLaunch (plain m List.mem_cons_self),
    asStatements_callsOrLaunch (ms := xs) (fun u hu => plain u (List.mem_cons_of_mem _ hu))]
  exact ⟨t.support, t.invariants, t.entry, t.further⟩

/-- LaunchesNone excludes the preparation point itself, even before
the environment has chosen whether members may overlap. -/
theorem noLaunchAt {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (land : LandsOn w permits src env start received ms ss n) :
    ∀ s f, Ready (ms n) s f → ¬ Reader.AtLaunch f := by
  rintro s f ready ⟨_, _, _, launch⟩
  rw [callerAt land ready] at launch
  cases launch

theorem Transfers.partsAt (t : Transfers R src env start track m xs)
    (plain : ∀ s f, Ready m s f → ¬ Reader.AtLaunch f)
    (onReturn : ReturnGoesOn R src env start m xs)
    (priorRows : ∀ u ys, (u :: ys) <:+ xs → RowResults R src env start u ys)
    (localRows : ∀ u ∈ m :: xs, RowsStayLocalIn (R.started src start received) env u) :
    PartsAt R src env start received m xs where
  launch := fun s f ready atSite => (plain s f ready atSite).elim
  steps := fun u ys sub => (priorRows u ys sub).steps
  expressions := fun u ys eq => (priorRows u ys (by rw [eq]; exact List.suffix_refl _)).expressions
  localReturns := t.localReturns
  externalReturns := t.externalReturns
  invariants := t.invariants
  entries := t.entries
  store := t.store
  guarantees := returnGives t.callee onReturn
  inPlace := t.inPlace
  host := t.host
  entry := t.entry
  further := t.further
  local_ := localRows

/-- The remaining ownership effects of the selected steps. Each concerns
the incoming history, before any question at its last machine. -/
structure SelectedEffects (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart)
    (m : Machine SourcePt) (xs : List (Machine SourcePt)) : Prop where
  joined : ∀ s f, Ready m s f → Reader.Arrives (m :: xs) s f → JoinInterval R src m xs s f
  others : Others.OthersLocal R src m xs
  incoming : ArrivalsReached R src env start m xs
  objects : ∀ u ys, xs = u :: ys → ObjectPrefix.ObjectStep R src env m u ys

theorem selectedLocal {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (land : LandsOn w permits src env start received ms ss n)
    (parts : PartsAt R src env start received (ms n) (prior ms n))
    (effects : SelectedEffects R src env start (ms n) (prior ms n)) :
    LocalAt R src env start received (ms n) (prior ms n) where
  source := land.source
  counted := land.stored
  localReturns := parts.localReturns
  externalReturns := parts.externalReturns
  invariants := parts.invariants
  entries := parts.entries
  store := parts.store
  guarantees := parts.guarantees
  inPlace := parts.inPlace
  host := parts.host
  entry := parts.entry
  further := parts.further
  back := fun s f ready arrives _ _ moment =>
    land.momentBack ready arrives (effects.joined s f ready arrives) moment
  others := effects.others
  incoming := effects.incoming
  prepares := fun s f ready comes => (noLaunchAt land s f ready comes.2).elim
  objects := effects.objects
  rows := .of_launchFree (b := R.started src start received) (sourceJudged land.accepts)
    land.contexts.sites land.rows.texts land.rows.once land.launchFree
  local_ := parts.local_

theorem programFacts (h : StaticPremises w permits src env start received) (covered : StepStaysCovered) :
    ProgramFacts R src :=
  ⟨codeKnown_of_static covered acceptedCodeFormed startedCallsPrecede h.accepts h.reads h.laws h.sound,
    h.accepts, h.reads, h.validity, h.types, h.contexts.sites⟩

#print axioms Transfers.edges
#print axioms selectedLocal

end Kernel.JointInduction.ReaderCalls
