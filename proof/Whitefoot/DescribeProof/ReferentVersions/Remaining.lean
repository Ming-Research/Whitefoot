module

public import Whitefoot.DescribeProof.ReferentVersions.RunCases
public import Whitefoot.DescribeProof.ReferentVersions.UnwrittenRuns
public import Whitefoot.DescribeProof.ReferentVersions.Uses

/-!
# What the parameters' versions still need (#2199)

The inductions over a run are proved: the version of a parameter's referent has a
content of its type while the parameter lasts, which one the function never assigns
does as long as it is valid, and a parameter used later is valid. They rest on
facts of one edge, one call, one loop or one use, which are stated here for every
program a piece takes. None of them says that a version
has content at a cut. `ParameterUsesChecked` does say that a parameter used later
is valid where the edge starts, by the machine's own test of its binding, and that
the acts before the use spare it. What is proved from it is the validity at each
cut between, with the parameter's version still the one it was entered with.

What an act through a reference needs of the version below its target rests on no use
(`targetVersionsThere`): a parameter the row writes is followed whatever its binding
holds, and the version of any other keeps its entry contents.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.FormalsApart

/-- A fact of the runs of one activation, for the function it runs and the row
checked at that function's entry. -/
abbrev RunFact : Type _ :=
  ∀ (_ : Reader) (_ : SourceProgram) (_ : StrandId) (_ : ActId) (_ : String) (_ : List RowEntry)
    (_ : List (String × FormalReads)) (_ : String → Prop) (_ : List (Machine SourcePt)), Prop

/-- `S` of every activation, with what earlier proofs give. -/
def EveryRun (S : RunFact) : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped →
  ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
    (start : EntryStart) (received : start.Formed),
    DescribePremises w permits src env start received → RaceFreeRuns (R.started src start received) env →
      ∀ (m : Machine SourcePt) (prior : List (Machine SourcePt)),
        DescribedSoFar (R := R) src env start received m prior →
        ∀ s id, ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
          S R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior)

/-- A loop's back edge comes from a run the loop's entry is on. -/
def LoopsPassTheirEntry : Prop :=
  EveryRun fun R src s id fn _ known used history => LoopEntryPassed R src s id fn known used history

/-- What a loop header lists of a referent is under the cuts of the row, where a write
below what a parameter refers to finds it filled. -/
def LoopHeadersUnderCuts : Prop := WrittenReferentsThere → EveryRun HeadersUnderCuts

/-- What a call writes under a parameter is under the cuts of the row, where a write
below what a parameter refers to finds it filled. -/
def CallWritesUnderCuts : Prop := WrittenReferentsThere → EveryRun CallsUnderCuts

/-- A parameter that ended before a call is not valid after it. -/
def EndedStayEnded : Prop :=
  EveryRun fun R src s id fn _ known used history => CallsBringNoneBack R src s id fn known used history

/-- Each use of a parameter's referent on an edge is one the source check admits:
the reference was valid where the edge starts, and no act before the use ends it. -/
def UsesChecked (R : Reader) (src : SourceProgram) (_ : Env) (_ : EntryStart)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) : Prop :=
  ∀ s f, EvaluatingFrame m s f → UseChecks R src m prior s f

def ParameterUsesChecked : Prop :=
  StepStaysCovered → AcceptedCodeFormed → SourceRootsTyped → EveryDescribed KeepsWays → ReferencesSelect →
    ReferentsTyped → EveryDescribed UsesChecked

/-- The versions below the targets selected through references, for one source program
whose writes find what they replace, from the cases of its runs. -/
theorem targets_from_cuts {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (filled : FilledAtSource R src env start received)
    (cuts : ∀ s id, ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
      RunCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior)) :
    TargetVersionsThere R src env start m prior := by
  intro p st a inputs from_ acts pre post listed eq b out taken v given cover
  subst eq
  obtain ⟨s, id, origin⟩ := origin_of_start from_
  obtain ⟨g, hg, name, body, row⟩ := origin_row h covered free so origin
  have each : ∀ r d, (st.applyAll pre).formal? r = some d → DescribeProof.SliceVersion (st.applyAll pre) v r d :=
    fun _ _ formal => slice_version h covered free so filled row hg (cuts s id g hg body row) origin name listed
      taken given cover formal
  constructor
  · intro act mem ref path place t target selected _ known
    obtain ⟨d, formal⟩ := Option.isSome_iff_exists.mp known
    exact (each _ d formal).content
  · intro act mem ref path place t target selected _ i rest below more d formal mode b es ks cap j q slot ver x root value
    exact (each _ d formal).filled ver root _ cap b es ks rfl j q slot x value

section Held

variable (covered : StepStaysCovered) (roots : SourceRootsTyped) (ways : EveryDescribed KeepsWays)
  (selects : ReferencesSelect) (refs : ReferentsTyped) (entries : LoopsPassTheirEntry)
  (headers : LoopHeadersUnderCuts) (calls : CallWritesUnderCuts) (ended : EndedStayEnded)
  (written : WrittenReferentsThere)

include covered roots ways selects refs entries headers calls ended written

/-- The cases of every activation, for both inductions. -/
theorem run_cuts {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
    {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior) (s : StrandId) (id : ActId) (g : SourceFn)
    (hg : g ∈ (R.source src).fns) (body : Body R.BodyTy) (row : FnRow R w src g body) :
    RunCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) where
  entered := entries covered acceptedCodeFormed roots ways selects refs R w permits src env start
    received h free m prior so s id g hg body row
  header := headers written covered acceptedCodeFormed roots ways selects refs R w permits src env start
    received h free m prior so s id g hg body row
  kept := ended covered acceptedCodeFormed roots ways selects refs R w permits src env start
    received h free m prior so s id g hg body row
  returned := calls written covered acceptedCodeFormed roots ways selects refs R w permits src env start
    received h free m prior so s id g hg body row

/-- The version of the referent of each parameter the function never assigns has a
content of its type at every cut of a transfer where the parameter is valid. -/
theorem versionsAndContents :
    EveryDescribed ReferentVersionsHeld ∧ EveryDescribed ReferentContentsHeld := by
  have filled := written covered acceptedCodeFormed roots ways selects refs
  have both : ∀ (R : Reader) (w : Witness R) (permits : HostPermits) (src : SourceProgram) (env : Env)
      (start : EntryStart) (received : start.Formed), DescribePremises w permits src env start received →
      RaceFreeRuns (R.started src start received) env → ∀ m prior,
      DescribedSoFar (R := R) src env start received m prior →
      ReferentVersionsHeld R src env start m prior ∧ ReferentContentsHeld R src env start m prior :=
    fun R w permits src env start received h free _ _ so => versions_from_cuts h covered free so
      (filled R w permits src env start received h free)
      (run_cuts covered roots ways selects refs entries headers calls ended written h free so)
  exact ⟨fun R w permits src env start received h free m prior so =>
      (both R w permits src env start received h free m prior so).1,
    fun R w permits src env start received h free m prior so =>
      (both R w permits src env start received h free m prior so).2⟩

theorem referentVersionsHeld : EveryDescribed ReferentVersionsHeld :=
  (versionsAndContents covered roots ways selects refs entries headers calls ended written).1

theorem referentContentsHeld : EveryDescribed ReferentContentsHeld :=
  (versionsAndContents covered roots ways selects refs entries headers calls ended written).2

/-- At every cut, the version of each parameter's referent a later act goes below
through a reference has content of its type, and each slot walked through is there,
whatever became of the parameter. -/
theorem targetVersionsThere : EveryDescribed TargetVersionsThere :=
  fun R w permits src env start received h free _ _ so => targets_from_cuts h covered free so
    (written covered acceptedCodeFormed roots ways selects refs R w permits src env start received h free)
    (run_cuts covered roots ways selects refs entries headers calls ended written h free so)

variable (uses : ParameterUsesChecked)
include uses

/-- Each parameter a remaining act uses is valid, in a row about to run and in one
that waits at an atomic statement. -/
theorem evaluatingParametersValid : EveryDescribed EvaluatingParametersValid := by
  intro R w permits src env start received h free m prior so
  have filled := written covered acceptedCodeFormed roots ways selects refs
  exact parameters_from_origins (runsKnown covered acceptedCodeFormed h.static) h.accepts h.validity
    (origin_cases h covered free so (filled R w permits src env start received h free)
      (run_cuts covered roots ways selects refs entries headers calls ended written h free so))
    (uses covered acceptedCodeFormed roots ways selects refs R w permits src env start received h free
      m prior so) env start

theorem parametersValid : EveryDescribed ParametersValid :=
  fun R w permits src env start received h free m prior so =>
    (evaluatingParametersValid covered roots ways selects refs entries headers calls ended written uses R w permits
      src env start received h free m prior so).ready

end Held

end Kernel.ReferentVersions
