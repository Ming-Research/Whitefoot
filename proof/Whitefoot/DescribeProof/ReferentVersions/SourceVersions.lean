module

public import Whitefoot.DescribeProof.ReferentVersions.LoopEntries
public import Whitefoot.DescribeProof.ReferentVersions.CallRuns

/-! # Version and use inductions specialized to one source (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.FormalsApart

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

section Source

variable (covered : StepStaysCovered) (roots : SourceRootsTyped) (ways : EveryDescribed KeepsWays)
  (selects : ReferencesSelect) (refs : ReferentsTyped) (h : DescribePremises w permits src env start received)
  (free : RaceFreeRuns (R.started src start received) env)
  (lengths : R.NoLengthReferences src) (entries : R.NoEntrySelections src)

include covered roots ways selects refs h free lengths entries

/-- Each write through a reference of this source finds what it replaces. -/
theorem source_filled : FilledAtSource R src env start received := fun n later earlier =>
  writtenReferentsThere_of covered acceptedCodeFormed roots ways selects refs
    R w permits src env start received h free n later earlier lengths entries

variable (so : DescribedSoFar (R := R) src env start received m prior)

include so

/-- The cases of every activation of this source. The restrictions are on this program
alone, even when a run is followed to an earlier machine. -/
theorem source_cuts (s : StrandId) (id : ActId) (g : SourceFn) (hg : g ∈ (R.source src).fns)
    (body : Body R.BodyTy) (row : FnRow R w src g body) :
    RunCuts R src s id g.name body.row (knownOf R src g) (UsedIn R src g.name) (m :: prior) := by
  have filled := source_filled covered roots ways selects refs h free lengths entries
  exact ⟨loopsPassTheirEntry_of covered acceptedCodeFormed roots ways selects refs
      R w permits src env start received h free m prior so s id g hg body row lengths entries,
    headersUnderCuts_at covered roots ways selects refs h free so filled s id hg row,
    endedStayEnded covered acceptedCodeFormed roots ways selects refs
      R w permits src env start received h free m prior so s id g hg body row,
    callsUnderCuts_at covered roots ways selects refs h free so filled s id hg row⟩

/-- The versions and contents of the referents. Only the validity of the parameters used
later needs what the source check gives of each use (#2457). -/
theorem source_versions :
    ReferentVersionsHeld R src env start m prior ∧ ReferentContentsHeld R src env start m prior ∧
    (UsesChecked R src env start m prior → EvaluatingParametersValid R src env start m prior) := by
  have filled := source_filled covered roots ways selects refs h free lengths entries
  have all := source_cuts covered roots ways selects refs h free lengths entries so
  obtain ⟨versions, contents⟩ := versions_from_cuts h covered free so filled all
  exact ⟨versions, contents, fun uses =>
    parameters_from_origins (runsKnown covered acceptedCodeFormed h.static) h.accepts h.validity
      (origin_cases h covered free so filled all) uses env start⟩

/-- The version below each target a later act selects through a reference. -/
theorem source_targets : TargetVersionsThere R src env start m prior :=
  targets_from_cuts h covered free so (source_filled covered roots ways selects refs h free lengths entries)
    (source_cuts covered roots ways selects refs h free lengths entries so)

end Source

end Kernel.ReferentVersions
