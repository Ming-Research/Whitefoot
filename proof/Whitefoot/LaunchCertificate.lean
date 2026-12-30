import Whitefoot.LaunchSteps
import Whitefoot.SiteViewsFormed

/-! # The judge of a certified launch [PAR-3]

The fallback judge also accepts an empty list. Recover the loop from the
view and use permission at the source of the actual table lookup. -/

namespace Kernel.LaunchFrame

private theorem written {src : Source} {s : SourceSite} {ms : List (Member SitePlace)}
    {v : CertifiedLoop SitePlace} (view : s.view src ms = some (.certified v)) :
    ∃ l, s.loops src = [l] ∧ l.location = v.location ∧ l.steps = some v.steps := by
  cases form : s.form with
  | run => simp [SourceSite.view, form] at view
  | loop =>
    rcases ms with _ | ⟨m, _ | ⟨m', ms⟩⟩ <;> simp [SourceSite.view, form] at view
  | certified =>
    rcases ms with _ | ⟨m, _ | ⟨m', ms⟩⟩ <;> simp only [SourceSite.view, form] at view
    · cases view
    · split at view
      · rename_i l loops
        obtain ⟨steps, read, eq⟩ := Option.map_eq_some_iff.mp view
        cases eq
        exact ⟨l, loops, rfl, read⟩
      · cases view
    · cases view

private theorem realJudge {prm : RowParams} {src : Source} {s : SourceSite} {l : CertifiedAt}
    (permission : sitePermitted prm src s = true) (member : l ∈ s.loops src) :
    ∃ j, l.judge prm src = some j := by
  unfold sitePermitted at permission
  split at permission
  · obtain ⟨_, _, checked⟩ := (Option.any_eq_true _ _).mp (Bool.and_eq_true_iff.mp permission).2
    have cert := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).2).2
    have all := (Bool.and_eq_true_iff.mp cert).1
    exact Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all l member)).1
  · contradiction

/-- The location comes from the written loop. Keep the actual first
match separately, so no injectivity of printed names is presumed. -/
theorem certifiedSource {base : SourceCodeK} {pt : SourcePt} {v : CertifiedLoop SitePlace}
    {b : Bool} {rels : List Stated}
    (view : (siteCodeOf base).launchView pt = .certified v)
    (checked : judgeProofSteps ((siteCodeOf base).judges.steps v) b v.steps = .ok rels) :
    ∃ s original l j reader st, (siteCodeOf base).siteAt pt = some s ∧
      s.loops base.source = [original] ∧ original.steps = some v.steps ∧
      original.location = v.location ∧
      (((siteCodeOf base).sites.flatMap (·.loops base.source)).find?
        (·.location == v.location)) = some l ∧
      l.location = v.location ∧ l.judge base.params base.source = some j ∧
      memberReads base.params base.source (l.pair.key false) = some reader ∧
      l.stateWith base.params base.source reader = some st ∧
      judgeProofSteps j b v.steps = .ok rels := by
  cases here : (siteCodeOf base).siteAt pt with
  | none => simp [SiteCode.launchView, here] at view
  | some s =>
    obtain ⟨ms, observed, _, made, seen, _⟩ := siteCode_launchView here
    rw [seen.symm.trans view] at made
    obtain ⟨original, singleton, loc, steps⟩ := written made
    let loops := (siteCodeOf base).sites.flatMap (·.loops base.source)
    have mem : original ∈ loops :=
      List.mem_flatMap.mpr ⟨s, List.mem_of_find?_eq_some here, by rw [singleton]; simp⟩
    cases found : loops.find? (·.location == v.location) with
    | none => exact absurd (beq_iff_eq.mpr loc) (List.find?_eq_none.mp found original mem)
    | some l =>
      have listedLoop : l ∈ (siteCodeOf base).sites.flatMap (·.loops base.source) :=
        List.mem_of_find?_eq_some found
      obtain ⟨owner, listed, member⟩ := List.mem_flatMap.mp listedLoop
      have permitted := (sitesOf_derived (show owner ∈ sitesOf base.params base.source from listed)).1
      obtain ⟨j, judge⟩ := realJudge permitted member
      obtain ⟨_, reader, st, read, entry, _⟩ := l.judge_formation judge
      refine ⟨s, original, l, j, reader, st, here, singleton, steps, loc, found,
        beq_iff_eq.mp (List.find?_some found), judge, read, entry, ?_⟩
      have same : (siteCodeOf base).judges.steps v = j := by
        change ((loops.find? (·.location == v.location)).bind
          (·.judge base.params base.source)).getD noSteps = j
        rw [found]
        change (l.judge base.params base.source).getD noSteps = j
        rw [judge]
        rfl
      rwa [same] at checked

#print axioms certifiedSource

end Kernel.LaunchFrame
