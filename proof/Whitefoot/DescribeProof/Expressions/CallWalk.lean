module

public import Whitefoot.DescribeProof.Expressions.ProjectedEntry
public import Whitefoot.DescribeProof.Expressions.Arguments
public import Whitefoot.DescribeProof.Expressions.OwnNames
public import Whitefoot.DescribeProof.Forms.Simple
public import Whitefoot.DescribeProof.InstanceArguments
public import Whitefoot.OwnProofs.ExitHistory
public import Whitefoot.OwnProofs.SharesKept

/-!
# Operand walks at a call or a stage of a result list (#2154)

The function and the reading identify the operands. The shape of the row
that executes them is supplied separately by the statement or list proof.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

/-! ## What the proofs of a machine's rows take -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- What is known of a machine whose rows take their acts, and of the machines
before it. -/
structure Known (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env) (start : EntryStart)
    (received : start.Formed) (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop where
  base : DescribePremises w permits src env start received
  free : RaceFreeRuns (R.started src start received) env
  so : DescribedSoFar (R := R) src env start received m prior
  covered : RunsCovered
  formed : AcceptedCodeFormed
  typed : SourceRootsTyped
  others : OthersAndAtomic
  ways : KeepsWays R src env start m prior
  selects : SelectsReferences R src env start m prior
  referents : TypesReferents R src env start m prior
  led : LeadsAlike R src env start m prior
  keys : KeepsRootKeys R src env start m prior
  writes : WritesTake R src env start m prior
  places : PlacesStep
  forms : ReferencesForm
  entries : EntriesForm
  selections : SelectionForm
  whole : KeySetsWhole R src env start m prior

variable {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}

namespace Known

/-- The premises common to completed calls and argument stops in each row
group. Neither the expression theorem nor a successor machine is needed. -/
theorem of_walks (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm) (whole : SelectingSetsWhole)
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (typed : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (references : ReferencesSelect) (referents : ReferentsTyped)
    (known : ReferentsKnown) (led : ReferentsLedAlike) (keys : EveryDescribed KeepsRootKeys)
    (writes : EveryDescribed WritesTake) (others : OthersAndAtomic)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) :
    Known w permits src env start received m prior :=
    ⟨h, free, so, covered, formed, typed, others,
      ways R w permits src env start received h free m prior so,
      references covered formed ways R w permits src env start received h free m prior so,
      referents covered formed typed ways references R w permits src env start received h free m prior so,
      led covered formed typed ways references referents known R w permits src env start received h free m prior so,
      keys R w permits src env start received h free m prior so,
      writes R w permits src env start received h free m prior so, places, forms, entries, selections,
      whole R w permits src env start received h free m prior so⟩

/-- Coverage at the calling point supplies a valuation before any argument act. -/
theorem begin_walk (H : Known w permits src env start received m prior)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs) :
    FormsProof.Along R src m prior s f st inputs [] (R.reading src m prior s f) inputs := by
  obtain ⟨st', v, at_, holds, covers, _⟩ := H.covered R src H.base.accepts H.base.reads H.base.laws H.base.sound
      _ _ inputs (FormsProof.standing_run stands.standing)
  have same : st' = st := Option.some.inj (at_.symm.trans state)
  subst st'
  exact FormsProof.Along.start state stands ⟨v, holds, covers⟩

theorem reach (H : Known w permits src env start received m prior) :
    Reaches (R.started src start received) env (Machine.start (R.started src start received)) m :=
  newest_reached H.so.execution

/-- The row of the machine was executed as its node has it. -/
theorem runs (H : Known w permits src env start received m prior) : RunsAt w permits src env start received m :=
  H.base.runsAt H.free H.reach

theorem tries (H : Known w permits src env start received m prior) : AttemptsMatch w src env start received :=
  H.base.tries H.free

/-- A strand reaches each place its code names. -/
theorem straight (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) : strand.reach.redirect = [] :=
  Hold.reach_redirect_nil _ (exitStackOrigins _ _ _ (w.realized src env start received).run m s strand
    H.runs.owned.1 ready.1 found).1

theorem own (H : Known w permits src env start received m prior) (ready : Ready m s f) (found : m.strand? s = some strand) :
    f.readAct = f.act := by
  obtain ⟨_, st, found', _, _, _, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (found'.symm.trans found)
  exact Others.read_own H.runs.toLandsAt found (by rw [frames]; exact List.mem_cons_self)

/-- The first read of an update and the walk after a take use the same
premises as the ordinary arguments. -/
theorem for_reading (H : Known w permits src env start received m prior)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (listed : (tree, rd, fuel, f.point.pos, written) ∈ rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point) {E : Prop}
    (K : Walking (R.setting src) SourcePt f.readAct E)
    (ready : Ready m s f)
    (edge : ∀ {acts st a held}, K.Edge acts st a held → EdgeOf R src m prior s f acts st a held)
    (valid : ∀ {row acc st a}, K.Stands row acc st a → ValidWith m s f.readAct acc st a)
    (sets : ¬ E → ∀ {acc st a}, ¬ K.Stands (.outside "the selecting key set is malformed") acc st a) :
    OperandPremises env start received m prior s f K fn rd f.point.pos written where
  premises := ⟨w, permits, H.base.static⟩
  so := H.so
  storeCounts := H.runs.toLandsAt.countedAt
  projectedEmpty := projected_at_machine H.runs (.inl ready)
  projectedApart := projected_apart H.runs H.covered H.so (.inl ready)
  covered := H.covered
  formed := H.formed
  typed := H.typed
  others := H.others
  ways := H.ways
  selects := H.selects
  referents := H.referents
  led := H.led
  keys := H.keys
  fn_ := fn_
  reads := ⟨tree, fuel, listed⟩
  active := .inl ready
  inRow := fun e stands => ⟨_, (edge e).on, valid stands, (edge e).placed⟩
  edge := fun e => (edge e).on
  sets := sets

end Known

end Kernel.DescribeProof.CallTaken
