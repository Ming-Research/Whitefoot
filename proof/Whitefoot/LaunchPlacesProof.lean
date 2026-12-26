import Whitefoot.SourceLaunches
import Whitefoot.ViewsProof.DuringCall

/-!
# What the judges separate at a launch is apart (part L12)

`launchesSeparate` proves the part of chapter 12's race statement that speaks
of non-overlap (`LaunchesSeparate`) for the reading `launchDenotes`, from
conditions that a reader's judges, answers and views meet (`LaunchPlaces.lean`).
The containers of all the places of a site are selected at one launching
machine, and each member's symbols are renamed apart from the other's, so the
proof is OWN-7's judgment in that machine's store under one valuation
(`ViewsProof.locationsApart_duringCall`).
-/

namespace Kernel

variable {C P Q T : Type} [Code C P] [DecidableEq T] {env : Env} {J : Judges Q}

/-- For any code, at any of its launches: a run of statements, a counted loop
or one with a certificate. The places of both members are selected in the one
store of the launch, each under its own member's values. -/
theorem launchesSeparate_of {c : C} {r : LaunchReading P Q T}
    (own7 : ∀ m₀ f, LaunchingAt c env m₀ f → SeparatesAt J r f.point) (facts : LaunchFactsHold c env J r)
    (widened : WidenedApartHolds c env J r) : LaunchesSeparate c env J r.views (launchDenotes r) := by
  intro _ _ _ _ _ _ o n k k' p q x y ne hx hy says
  obtain ⟨launch, lp, l, v, el, hv, sl, selx, ex, x, px, rfl⟩ := hx
  obtain ⟨_, lq, l', v', el', hv', sl', sely, ey, y, qy, rfl⟩ := hy
  have L := launch.choose_spec
  have launching : LaunchingAt c env launch.choose.1 launch.choose.2 := by
    obtain ⟨st, members, cells, next, _, site, _⟩ := L.passed
    exact ⟨L.reached, L.raceFree, st, members, cells, next, site⟩
  have asked : ∃ ask, r.Asked J launch.choose.2.point k k' p q ask := by
    rcases says with h | ⟨lower, cl, b, rels, view, steps, h⟩
    · exact ⟨none, h⟩
    · unfold viewsAt at view
      rw [LaunchViews.launched_point L] at view
      exact ⟨some rels, lower, cl, b, view, steps, h⟩
  obtain ⟨ask, asked⟩ := asked
  have pair : r.Pair J launch.choose.2.point k k' p q ask l l' := ⟨ne, lp, lq, asked, el, el'⟩
  have compared : r.Compared J launch.choose.1 launch.choose.2 p q ask l l' v v' := ⟨k, k', pair, hv, hv'⟩
  have F := facts _ _ launching
  obtain ⟨left, right⟩ := F.joins _ _ _ _ _ _ _ compared
  refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp ?_ (r.keeps _ _ _ _ over)
  refine ViewsProof.locationsApart_duringCall (val := r.joined v v')
    (targets := r.targets launch.choose.1 launch.choose.2) F.cells (F.answers _ _ _ _ _ _ _ compared)
    F.references (own7 _ _ launching _ _ _ _ _ _ _ pair) (fun answered => ?_) ?_ ?_ ?_ ?_
    (x := selx) (y := sely) ?_ ?_ x px y qy
  · by_cases same : comparedPaths (l.mapSyms (r.side false)).duringCall (l'.mapSyms (r.side true)).duringCall =
        comparedPaths (l.mapSyms (r.side false)) (l'.mapSyms (r.side true))
    · rw [same]
      exact F.apart _ _ _ _ _ _ _ compared answered sl sl'
    · exact widened _ _ launching _ _ _ _ _ _ _ compared answered same sl sl'
  · rw [Loc.duringCall_mapSyms, Loc.heldAt_mapSyms, left]
    exact sl.held
  · rw [Loc.duringCall_mapSyms, Loc.heldAt_mapSyms, right]
    exact sl'.held
  · rw [Loc.duringCall_mapSyms, Loc.targetHeld_mapSyms, left]
    exact sl.target
  · rw [Loc.duringCall_mapSyms, Loc.targetHeld_mapSyms, right]
    exact sl'.target
  · rw [Loc.duringCall_mapSyms, Loc.select_mapSyms, left]
    exact ex
  · rw [Loc.duringCall_mapSyms, Loc.select_mapSyms, right]
    exact ey

/-- For a source's code with sites, of whichever form. -/
theorem launchesSeparate {c : SiteCode} {r : LaunchReading SourcePt Q T} (own7 : SeparatesAsOwn7 c J r)
    (facts : LaunchFactsHold c env J r) (widened : WidenedApartHolds c env J r) :
    LaunchesSeparate c env J r.views (launchDenotes r) := by
  refine launchesSeparate_of (fun m₀ f launching => ?_) facts widened
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, row⟩ := launching
  obtain ⟨s, here, _⟩ := SiteCode.launch_row row
  exact own7 f.point s here

-- The axioms the theorem depends on, printed where it is built.
#print axioms launchesSeparate

end Kernel
