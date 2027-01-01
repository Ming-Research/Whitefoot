module

public import Whitefoot.SafetyProof.ReaderCalls
public import Whitefoot.SafetyProof.SelectedMoments
public import Whitefoot.SafetyProof.ReaderReturns
public import Whitefoot.DescribeProof.Prefix
public import Whitefoot.DescribeProof.StartsPrecede

/-! # The local description and the measured edges of a Reader arrival -/

@[expose] public section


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
  /-- The entry of the linked definition that runs here. The general theorem
  takes race freedom of every run, so it is asked at this machine instead. -/
  library : LibraryEntered R src env start m xs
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
    (localRows : ∀ u ∈ m :: xs, RowsStayLocalIn (R.started src start received) env u)
    (seen : EdgesSeen R src m xs) :
    PartsAt R src env start received m xs where
  launch := fun s f ready atSite => (plain s f ready atSite).elim
  steps := fun u ys sub => (priorRows u ys sub).steps
  expressions := fun u ys eq => (priorRows u ys (by rw [eq]; exact List.suffix_refl _)).expressions
  library := fun u ys eq => (priorRows u ys (by rw [eq]; exact List.suffix_refl _)).library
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
  seen := seen
  local_ := localRows

/-- The remaining ownership effects of the selected steps. Each concerns
the incoming history, before any question at its last machine. -/
structure SelectedEffects (R : Reader) (src : SourceProgram) (env : Env)
    (m : Machine SourcePt) (xs : List (Machine SourcePt)) : Prop where
  others : Others.WaitingRoots R src m xs
  incoming : Arrivals.ArrivalEdges R src m xs
  objects : ∀ u ys, xs = u :: ys → ObjectPrefix.ObjectActions R src env m u ys

theorem selectedWithin {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (land : LandsOn w permits src env start received ms ss n) :
    ∀ u ∈ ms n :: prior ms n, Arrivals.HoldsWithin u.store := by
  intro u mem
  obtain ⟨_, xs, hist⟩ := List.append_of_mem mem
  have sub : (u :: xs) <:+ ms n :: prior ms n := ⟨_, hist.symm⟩
  obtain ⟨i, le, rfl, _⟩ := SelectedPrefix.suffix sub
  exact Arrivals.holds_within_on (R := (w.realized src env start received).selected ms ss n)
    rfl (land.inputs.arrived le)

open StrandLocal in
/-- A strict predecessor already proved where its state can read. The
actual intervening step preserves those roots for an unchanged strand. -/
theorem selectedOthers {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (land : LandsOn w permits src env start received ms ss n)
    (past : ∀ u ys, (u :: ys) <:+ prior ms n → OthersKeep R src env u ys)
    (roots : Others.WaitingRoots R src (ms n) (prior ms n)) :
    Others.OthersLocal R src (ms n) (prior ms n) where
  toWaitingRoots := roots
  kept := by
    intro u ys eq s f ready same
    cases n with
    | zero => cases eq
    | succ i =>
      rw [prior] at eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      have lt := Nat.lt_succ_self i
      have step := land.inputs.path.taken i lt
      obtain ⟨live, st, found, _, _, _, rest, frames⟩ := ready_of_same (running_of_stepAt step) ready same
      have reach := (land.inputs.path.cut (Nat.le_of_lt lt)).reaches
      obtain ⟨other, away⟩ := Others.source_other (StrandSteps.steady reach) step ready.1 found same
      obtain ⟨kept, ⟨new, trace, quiet⟩, _⟩ :=
        land.inputs.otherEffects lt other away found (by rw [frames]; exact List.cons_ne_nil _ _)
      have own : f.readAct.1 = s := by
        rw [land.readsAt (List.suffix_refl _) ready]
        have ids := (land.inputs.frameIds (Nat.le_of_lt lt) live (List.mem_of_find?_eq_some found)).2
        exact (ids f (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
      refine ⟨Readable ActOrder.machine.home s st.holding, kept, fun _ => own,
        ⟨new, trace, fun e he => quiet e he _ own⟩, ?_⟩
      intro state state_
      have before := past (ms i) (prior ms i) (List.suffix_refl _)
      refine Arrivals.placed_readable (R := R) (src := src) (m := ms i) (prior := prior ms i)
        (f := f) ?_ own (fun o no => before.apart s f st rest o found frames no state state_)
      exact selectedWithin (land.cut (Nat.le_of_lt lt))

/-- The source of the last step is strict, including for a host step.
Only the actions concerning creation, handback and waits remain local inputs. -/
theorem selectedObjects {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (land : LandsOn w permits src env start received ms ss n)
    (actions : ∀ u ys, prior ms n = u :: ys → ObjectPrefix.ObjectActions R src env (ms n) u ys) :
    ∀ u ys, prior ms n = u :: ys → ObjectPrefix.ObjectStep R src env (ms n) u ys := by
  intro u ys eq
  refine ⟨actions u ys eq, ?_⟩
  cases n with
  | zero => cases eq
  | succ i =>
    rw [prior] at eq
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    have lt := Nat.lt_succ_self i
    intro o there unheld
    exact Kernel.UnheldStates.run_left (land.inputs.reached lt) (land.inputs.path.taken i lt) unheld there

/-- Each store is justified by its own cut. The endpoint uses only
arrival facts, before its running row has been proved. -/
theorem selectedArrivals {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (land : LandsOn w permits src env start received ms ss n)
    (covered : StepStaysCovered) (facts : ProgramFacts R src)
    (others : Others.OthersLocal R src (ms n) (prior ms n))
    (edges : Arrivals.ArrivalEdges R src (ms n) (prior ms n)) :
    ArrivalsReached R src env start (ms n) (prior ms n) := by
  have ex := actual land.inputs.path.run
  refine Arrivals.arrivals_of_edges land.toStaticPremises covered facts.known facts.parts ex (selectedWithin land) ?_ ?_
    (Others.others_at facts.known.states facts.validity ex others) edges
  · intro s f ready
    refine ⟨fun _ => callerAt land ready, land.readsAt (List.suffix_refl _) ready, ?_⟩
    obtain ⟨live, st, found, _, _, _, _, frames⟩ := ready
    have ids := (land.inputs.frameIds (Nat.le_refl n) live (List.mem_of_find?_eq_some found)).2
    exact (ids f (by rw [frames]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
  · intro u ys sub s g ready
    obtain ⟨_, _, rfl, _, old, _⟩ := land.earlier sub
    exact callerAt old ready

theorem selectedLocal {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {n : Nat}
    (land : LandsOn w permits src env start received ms ss n)
    (covered : StepStaysCovered) (facts : ProgramFacts R src)
    (parts : PartsAt R src env start received (ms n) (prior ms n))
    (past : ∀ u ys, (u :: ys) <:+ prior ms n → OthersKeep R src env u ys)
    (effects : SelectedEffects R src env (ms n) (prior ms n)) :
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
  seen := parts.seen
  back := fun _ _ ready arrives _ _ moment => land.momentBack ready arrives moment
  others := selectedOthers land past effects.others
  incoming := selectedArrivals land covered facts (selectedOthers land past effects.others) effects.incoming
  prepares := fun s f ready comes => (noLaunchAt land s f ready comes.2).elim
  objects := selectedObjects land effects.objects
  rows := .of_launchFree (b := R.started src start received) (sourceJudged land.accepts)
    land.contexts.sites land.rows.texts land.rows.once land.launchFree
  local_ := parts.local_

theorem programFacts (h : StaticPremises w permits src env start received) (covered : StepStaysCovered) :
    ProgramFacts R src :=
  ⟨codeKnown_of_static covered acceptedCodeFormed startedCallsPrecede h.accepts h.reads h.laws h.sound,
    h.accepts, h.reads, h.validity, h.types, h.contexts.sites⟩

#print axioms Transfers.edges
#print axioms selectedOthers
#print axioms selectedObjects
#print axioms selectedArrivals
#print axioms selectedLocal

end Kernel.JointInduction.ReaderCalls
