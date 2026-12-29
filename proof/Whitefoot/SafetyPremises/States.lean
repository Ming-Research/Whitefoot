import Whitefoot.SafetyPremises.Common

namespace Kernel

variable {R : Reader} (w : Witness R) (src : SourceProgram) (env : Env) (start : EntryStart)
  (received : start.Formed)

/-! ## Chapters 8, 10 and 11 -/

/-- An execution up to the machine took a group's permission, whose members
are strands of their own. A machine keeps every member its execution began, so
this and `NoneTaken` speak of the whole execution so far. -/
def MembersOverlapped {P : Type} (m : Machine P) : Prop := ∃ x ∈ m.members, x.2.taken = true

/-- Each machine is of one of the two kinds. -/
theorem memberKinds {P : Type} (m : Machine P) : NoneTaken m ∨ MembersOverlapped m := by
  by_cases taken : ∃ x ∈ m.members, x.2.taken = true
  · exact .inr taken
  · refine .inl fun x hx => ?_
    cases h : x.2.taken with
    | false => rfl
    | true => exact absurd ⟨x, hx, h⟩ taken

/-- The running frame of strand `s`, where it has one, stands in a function of
the source. -/
def RunsSource (m : Machine SourcePt) (s : StrandId) : Prop :=
  ∀ st f rest, m.strand? s = some st → st.frames = f :: rest → R.InSource src f.point

/-- What the states give of the executions that overlap no members, whose
newest machine is `NoneTaken`.

- `describes`: every strand that executes a row of the source next is reached by
  a symbolic run of its activation (`ArrivalsDescribedIn`).
- `stops`: where the states cover those strands, no strand of the newest
  machine whose running frame, where it has one, is in the source is stuck for a
  reason of an operation's, a subscript's or a run's, since acceptance derived
  its obligation. Of a strand in a definition the build supplies it says nothing
  (`SuppliedEntered`). A strand that waits at a guard is among them: it executes
  no row next, so `describes` does not speak of it. -/
structure DescribedInOrder : Prop where
  describes : RaceFreeRuns (R.started src start received) env → ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → NoneTaken m →
    ArrivalsDescribedIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      ((m :: prior).map (Machine.asStatements (R.code src)))
  stops : RaceFreeRuns (R.started src start received) env → ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → NoneTaken m →
    ArrivalsCoveredIn (R.setting src) (R.symbolic src) (R.derives src) (R.history src)
      (R.symbolic src).joinOf (R.symbolic src).preds (R.symbolic src).opens referentBinding SPt.of (R.InSource src)
      ((m :: prior).map (Machine.asStatements (R.code src))) →
    ∀ (s : StrandId) (why : String), RunsSource (R := R) src m s →
      stepStrand (R.started src start received) env m s = .stop (.stuck why) → stuckOwner why ≠ some .operations

/-- What the trusted base's condition on the supplied definitions
(`SuppliedMeets`) speaks of: strand `s` runs, in the frame `f` of the machine
`m`, the definition of the function `fn`, in the activation that frame `f₀` of
strand `s₀` had at the definition's entry in the machine `m₀`, and what the
declaration of `fn` asks at its entry held there. -/
structure SuppliedRuns (m₀ : Machine SourcePt) (s₀ : StrandId) (st₀ : Strand SourcePt) (f₀ : Frame SourcePt)
    (m : Machine SourcePt) (s : StrandId) (st : Strand SourcePt) (f : Frame SourcePt) (fn : String)
    (sig : EntrySig (R.setting src)) (ty : (R.setting src).Ty)
    (written : List (R.setting src).Ty) : Prop where
  began : RunningFrom (R.code src) env (R.startOf src start) m₀ s₀ st₀ f₀
  entry : (R.layout src).entry fn = some f₀.point
  first : (R.layout src).supplied f₀.point = some fn
  since : Reaches (R.code src) env m₀ m
  runs : RunningFrom (R.code src) env (R.startOf src start) m s st f
  act : f.act = f₀.act
  point : (R.layout src).supplied f.point = some fn
  declared : R.declaration src fn = some (sig, ty, written)
  meets : EntryMeets (R.setting src) sig
    (arrivalRead (R.setting src) (R.history src) referentBinding none s₀ f₀ m₀)

/-- What the calls of the source give the definitions the build supplies, in
one machine of an execution that overlaps no members. No state describes a
frame in such a definition, so that no strand is stuck there follows from the
trusted base (`SuppliedMeets`), which asks these of the caller.

- `entries`: a frame that executes a row of no function of the source runs a
  supplied definition, entered with its declaration's conditions met.
- `runs`: a strand in such a frame that is stuck for a reason of an
  operation's is at a row. A guard it waits at gives no such reason
  (`SuppliedGuardsDefined`), and what a strand owes after a row is stuck for
  reasons of other parts.

`suppliedEntriesMeet` (`DescribeProof/SuppliedEntry.lean`) gives it. -/
structure SuppliedEntered (m : Machine SourcePt) : Prop where
  entries : ∀ s st f, RunningFrom (R.code src) env (R.startOf src start) m s st f → ¬ R.InSource src f.point →
    ∃ m₀ s₀ st₀ f₀ fn sig ty written, SuppliedRuns (R := R) src env start m₀ s₀ st₀ f₀ m s st f fn sig ty written
  runs : ∀ s why, ¬ RunsSource (R := R) src m s → stepStrand (R.code src) env m s = .stop (.stuck why) →
    stuckOwner why = some .operations →
      ∃ st f, RunningFrom (R.code src) env (R.startOf src start) m s st f ∧ ¬ R.InSource src f.point

/-- What `StepStaysCovered` and `DescribedRunsCovered` take beside
acceptance (part L8), and what chapter 8 concludes from covered states.

- `laws`: the operation table, the theory step and the type properties meet
  the laws the states read (parts L3 and L5). `ChapterInput.stateLaws` gives
  them of the chapters' setting, from the laws of rows (#2085) and of types and
  parts (#2084) still open. `theoryFieldsSound`
  gives the theory's laws of a setting whose theory step and least bound are
  `ObligationProblem.contra` and `ObligationProblem.sup`.
- `sound`: the one derivation is sound. `stateDerivationSound` gives it from
  `laws` where the reading's derivation is `ObligationProblem.derives` (#1881).
  Soundness takes two things of an arrival. The stores hold the named
  constants as the setting folds them: `storesFold_of_run` gives it along a
  run. Each reference an obligation reads through points where the state
  records (`FrameSources`): #2088 owes it at the frames of a run, and
  `inOrder` says who owes it elsewhere.
- `ordered`: the symbolic code read from the source lists its points in an
  order (part L8, from `DescribeStatements/Composition.lean`).
  That each of its steps is formed is a condition
  of acceptance (`unformedSteps`).
- `inOrder`: the executions that take no parallel group's permission, whose
  members, if any, are read as the statements they are of the activation that
  reached them (`PointReading`; #1881, from the same statements). What a sound
  derivation asks of an arrival is among them: that each reference the clauses
  of a loop's header or of an invariant statement read through points where the
  state records (`ReadSources`, `ClauseReadsAvailable`, #2029), and each that an
  exit's clauses read through (`ExitSources`, proved from saved entry versions
  in `DescribeProof/CalleeEnds/ExitSources.lean`, #2189). Each write leaves a
  value (`WriteGives`), as the accounts of row evaluation, body returns and
  in-place calls in `research/investigations/spec-redesign/LEAN-L8/` explain;
  and that each value whose measure a relation of the state reads has
  its type (`MeasuresTyped`, #1967).
- `supplied`: in the same executions, each frame that runs a definition the
  build supplies was entered as its declaration asks (`SuppliedEntered`). With
  the trusted base (`SuppliedMeets`) no strand is stuck there (#2176).
- `overlapped`: of an execution that takes a permission, only that no strand is
  stuck for a reason of an operation's, a subscript's or a run's [SAFE-1], since
  PAR-1 derives each member's obligations with no fact an earlier member
  establishes (#893). It asks nothing of the members' arrivals: a member may
  arrive before an earlier one has written what the state records, so the states
  need not cover them, and SAFE-2 does not speak of them. It speaks of a strand
  in a supplied definition too. -/
structure StatePremises : Prop where
  laws : StateLaws (R.setting src)
  sound : DerivesSound (R.setting src) (R.derives src)
  ordered : SymCode.Ordered (R.symbolic src)
  inOrder : DescribedInOrder (R := R) src env start received
  supplied : RaceFreeRuns (R.started src start received) env → ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → NoneTaken m → SuppliedEntered (R := R) src env start m
  overlapped : RaceFreeRuns (R.started src start received) env → ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
    Execution (R.started src start received) env (m :: prior) → MembersOverlapped m →
    ∀ (s : StrandId) (why : String), stepStrand (R.started src start received) env m s = .stop (.stuck why) →
      stuckOwner why ≠ some .operations

end Kernel
