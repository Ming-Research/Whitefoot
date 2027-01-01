module

public import Whitefoot.DescribeProof.ReferentVersions.LoopVisits
public import Whitefoot.DescribeProof.ReferentVersions.CallValidity
public import Whitefoot.DescribeProof.ReferentVersions.Occupied

/-! # First entry of the loops an activation revisits (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open DescribeProof DescribeProof.FormalsApart

/-- The loop argument needs occupancy only for the source under consideration. -/
theorem loopsPassWithOccupancy {R : Reader} {w : Witness R} {permits : HostPermits}
    {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (covered : RunsCovered) (formed : AcceptedCodeFormed) (roots : SourceRootsTyped)
    (ways : EveryDescribed KeepsWays) (selects : ReferencesSelect) (refs : ReferentsTyped)
    (h : DescribePremises w permits src env start received) (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (s : StrandId) (id : ActId) (g : SourceFn) (hg : g ∈ (R.source src).fns)
    (body : Body R.BodyTy) (row : FnRow R w src g body) (filled : FilledAtSource R src env start received) :
    LoopEntryPassed R src s id g.name (knownOf R src g) (UsedIn R src g.name) (m :: prior) := by
  have kept := endedStayEnded covered formed roots ways selects refs R w permits src env start received
    h free m prior so s id g hg body row
  refine LoopBack.passed ?_ h.accepts h.reads h.laws
  constructor
  · intro ms p a inputs within trace name st state pre b out listed taken given
    exact traced_back (post := []) h covered free so filled trace within hg name state
      (by rw [List.append_nil]; exact listed) taken given
  · intro ms p a inputs within trace name a1 args a2 q b after back ended given
    cases back with
    | mk _ _ pre post info st _ _ _ _ _ _ _ params result view into state taken ret entry posts invs rest =>
      obtain ⟨edge, _, _⟩ := call_transfer h.accepts h.reads into state
      obtain ⟨_, ⟨first, holds, cover, _⟩, _⟩ := (unplaced_kept rest given).1
      have before := traced_back (post := []) h covered free so filled trace within hg name state
        (by rw [List.append_nil]; exact edge) taken ⟨first, holds⟩
      have same := kept _ _ _ _ within trace name q a1 args a2 ended pre post info st into state taken
        ⟨first, holds, cover⟩ (ret first holds cover).1.1.2.1
      exact (before.trans same).trans (returned_back h covered free so filled trace within hg name state
        ended into taken ret entry posts invs rest given)
  · intro ms p a inputs within trace name b settled valid
    exact settled_back h covered so trace within hg name settled.2.1 valid

theorem loopsPassTheirEntry_of :
    EveryRun fun R src s id fn _ known used history =>
      R.NoLengthReferences src →
      LoopEntryPassed R src s id fn known used history := by
  intro covered formed roots ways selects refs R w permits src env start received h free m prior so
    s id g hg body row lengths
  have filled := fun n later proof =>
    writtenReferentsThere_of covered formed roots ways selects refs R w permits src env start received
      h free n later proof lengths
  exact loopsPassWithOccupancy covered formed roots ways selects refs h free so
    s id g hg body row filled

end Kernel.ReferentVersions
