import Whitefoot.FormedRows.Points
import Whitefoot.RowReasons

/-! # The points reached by a launch

The starter goes on at the statement continuation of the last member
or at the exit of the loop. Each member starts in its own region.
-/

namespace Kernel.FormedRows

def Step (c : SiteCode) (ctl : Control SourcePt) : Prop :=
  Finish True ctl ∧ ∀ q ∈ ctl.reaches, Valid c q

abbrev RowSteps (c : SiteCode) := RowEnds (Step c) Other

variable {c : SiteCode} {pt : SourcePt} {s : SourceSite} {f : SourceFn}

theorem Step.go (h : Valid c pt) : Step c (.goto pt) := by
  refine ⟨True.intro, ?_⟩
  simpa [Control.reaches, Control.entries, Control.memberEntries, Control.continuations] using h

theorem Step.launch {ms : List (SourcePt × List (String × Held))} {cells : List Cell}
    (each : ∀ e ∈ ms, Valid c e.1) (next : Valid c pt) : Step c (.overlap ms cells pt) := by
  refine ⟨True.intro, ?_⟩
  intro q mem
  change q ∈ [] ++ ms.map (·.1) ++ [pt] at mem
  rw [List.nil_append, List.mem_append] at mem
  rcases mem with entry | back
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp entry
    exact each e he
  · cases List.mem_singleton.mp back
    exact next

private theorem run_phase {last : SPos} {target : Arrival} {prm : RowParams} {src : Source}
    (found : s.positions.getLast?.bind (fun p => (followingWith f.body p).map (p, ·)) =
      some (last, target)) :
    let next := stmtContinuation posInfo f last target
    let called := (posInfo f last).any fun pi => callStatement prm src pi.stmt
    Phase prm src f next.1.1 (if next.1 == (last, 1) && !called then runLeavePhase else next.1.2) := by
  obtain ⟨p, _, eq⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨a, ha, same⟩ := Option.map_eq_some_iff.mp eq
  change (p, a) = (last, target) at same
  cases same
  dsimp only
  split
  · exact Phase.low
  · have ok : Arrivals prm src f (followingWith f.body last) := following_ok
    exact ok.continuation (p := last) (info := posInfo) (stmtContinuation posInfo f last target)
      (by rw [ha]; rfl)

theorem site_ends (sites : SitesFormed c) (site : c.siteAt pt = some s) (valid : Valid c pt)
    (act : ActId) : RowSteps c (siteRow c.base.params c.base.source s pt act) := by
  have hs : s ∈ c.sites := List.mem_of_find?_eq_some site
  have atSite := List.find?_some site
  simp only [Bool.and_eq_true] at atSite
  have name : s.fn = pt.fn := eq_of_beq atSite.1.1
  have same : SameFunction s.fn pt.inside := by rw [name]; exact valid.inside
  obtain ⟨f, fn, _, sound⟩ := sites s hs
  by_cases run : s.form = .run
  · simp only [run] at sound
    obtain ⟨ms, launch, each⟩ := RowReasons.mapM_ok_each (sound.2.2.1 pt.inside act pt.refs)
    simp only [siteRow, fn, run, launch]
    split
    rotate_left
    · exact refs_ends _ (fun _ => .finish _ (Step.go (Valid.launch (pt := pt) valid.inside))) _ _
    split
    · exact .outside _ (by decide +kernel)
    · rename_i found
      refine .finish _ (Step.launch ?_ (Valid.back fn same rfl (run_phase found)))
      intro e he
      obtain ⟨p, _, eq⟩ := each e he
      obtain ⟨pi, _, ⟨_, _, entry⟩ | entry⟩ := RowReasons.siteMember_entry eq
      · rw [entry]
        exact True.intro
      · rw [entry]
        exact Valid.next fn rfl rfl Phase.low
  · cases kind : s.form with
    | run => exact (run kind).elim
    | loop | certified =>
      simp only [kind] at sound
      obtain ⟨pi, info, stmt, _⟩ := sound
      have leave : Phase c.base.params c.base.source f s.first (leavePhase 1) := by
        apply Phase.leaving
        rw [prod_info info, stmt]
        decide
      simp only [siteRow, fn, kind, info]
      split
      · rename_i entered _
        refine .finish _ (Step.launch ?_ (Valid.back fn same rfl leave))
        intro e he
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
        exact Valid.next fn rfl rfl (enter_ok (p := s.first) (k := 0) _ entered)
      · exact .outside _ (by decide +kernel)

end Kernel.FormedRows
