module

public import Whitefoot.DescribeProof.ReferentVersions.LoopEntries

/-! # Version and use inductions specialized to one source (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.FormalsApart

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

/-- The two remaining cut obligations for this source and these machines. -/
def CutsAtSource (w : Witness R) (src : SourceProgram) (history : List (Machine SourcePt)) : Prop :=
  ∀ s id, ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
    HeadersUnderCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) history ∧
    CallsUnderCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) history

/-- No restriction on any other program is needed, even when following a
passage to an earlier machine. Only the validity result needs direct uses. -/
theorem source_versions (covered : StepStaysCovered) (roots : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (lengths : R.NoLengthReferences src) (entries : R.NoEntrySelections src)
    (cuts : CutsAtSource w src (m :: prior)) :
    ReferentVersionsHeld R src env start m prior ∧ ReferentContentsHeld R src env start m prior ∧
    (UsesChecked R src env start m prior → EvaluatingParametersValid R src env start m prior) := by
  have filled : FilledAtSource R src env start received := fun n later earlier =>
    writtenReferentsThere_of covered acceptedCodeFormed roots ways selects refs
      R w permits src env start received h free n later earlier lengths entries
  have all : ∀ s id, ∀ g ∈ (R.source src).fns, ∀ body : Body R.BodyTy, FnRow R w src g body →
      RunCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) := by
    intro s id g hg body row
    obtain ⟨header, returned⟩ := cuts s id g hg body row
    exact ⟨loopsPassTheirEntry_of covered acceptedCodeFormed roots ways selects refs
      R w permits src env start received h free m prior so s id g hg body row lengths entries,
      header, endedStayEnded covered acceptedCodeFormed roots ways selects refs
      R w permits src env start received h free m prior so s id g hg body row, returned⟩
  obtain ⟨versions, contents⟩ := versions_from_cuts h covered free so filled all
  exact ⟨versions, contents, fun uses =>
    parameters_from_origins (runsKnown covered acceptedCodeFormed h.static) h.accepts h.validity
      (origin_cases h covered free so filled all) uses env start⟩

end Kernel.ReferentVersions
