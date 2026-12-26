import Whitefoot.SourceLaunches
import Whitefoot.ViewsProof.DuringCall

/-!
# What the judges separate at a launch is apart (part L12)

`launchesSeparate` proves the part of chapter 12's race statement that speaks
of non-overlap (`LaunchesSeparate`) for the reading `launchDenotes`, from
conditions that a reader's judges, states and views meet (`LaunchPlaces.lean`).
All the places of a site are read at one launching machine, so the proof is
OWN-7's judgment in that machine's store
(`ViewsProof.locationsApart_duringCall`).
-/

namespace Kernel

variable {C P Q T : Type} [Code C P] [DecidableEq T] {env : Env} {J : Judges Q}

/-- For any code whose launches are of runs of statements, whose views have no
certificate. -/
theorem launchesSeparate_of_runs {c : C} {r : LaunchReading P Q T}
    (runs : ∀ m₀ f, LaunchingAt c env m₀ f → ∃ ms, r.views f.point = .run ms)
    (own7 : ∀ m₀ f, LaunchingAt c env m₀ f → SeparatesAt J r f.point) (facts : LaunchFactsHold c env J r)
    (widened : WidenedApartHolds c env J r) : LaunchesSeparate c env J r.views (launchDenotes r) := by
  intro _ _ _ _ _ _ o n k k' p q x y ne hx hy says
  obtain ⟨launch, lp, l, el, sl, selx, ex, px⟩ := hx
  obtain ⟨_, lq, l', el', sl', sely, ey, qy⟩ := hy
  have L := launch.choose_spec
  have launching : LaunchingAt c env launch.choose.1 launch.choose.2 := by
    obtain ⟨st, members, cells, next, _, site, _⟩ := L.passed
    exact ⟨L.reached, L.raceFree, st, members, cells, next, site⟩
  have proved : J.separate p q = .proved := by
    rcases says with h | ⟨_, _, _, _, view, _⟩
    · exact h
    · obtain ⟨ms, run⟩ := runs _ _ launching
      unfold viewsAt at view
      rw [LaunchViews.launched_point L] at view
      cases run.symm.trans view
  have pair : r.Separated J launch.choose.2.point l l' := ⟨k, k', p, q, ne, lp, lq, proved, el, el'⟩
  have F := facts _ _ launching
  refine ViewsProof.locationsApart_duringCall F.cells F.answers F.references (own7 _ _ launching l l' pair)
    (fun answered => ?_) sl.held sl'.held sl.target sl'.target ex ey x px y qy
  by_cases same : comparedPaths l.duringCall l'.duringCall = comparedPaths l l'
  · rw [same]
    exact F.apart l l' pair answered sl sl'
  · exact widened _ _ launching l l' pair answered same sl sl'

/-- For a source's code with sites, whose views have their members, whatever
its entry receives. -/
theorem launchesSeparate {c : Started SiteCode} {r : LaunchReading SourcePt Q T}
    (members : ViewsHaveTheirMembers c.code J r.views) (own7 : SeparatesAsOwn7 c.code J r) (facts : LaunchFactsHold c env J r)
    (widened : WidenedApartHolds c env J r) : LaunchesSeparate c env J r.views (launchDenotes r) := by
  have site : ∀ (m₀ : Machine SourcePt) (f : Frame SourcePt), LaunchingAt c env m₀ f →
      ∃ s, c.code.siteAt f.point = some s ∧ f.point.caller = none ∧ f.point.phase ≠ memberReturnPhase := by
    rintro m₀ f ⟨_, _, _, _, _, _, _, _, _, _, _, _, row⟩
    obtain ⟨s, _, here, caller, phase, _⟩ := SiteCode.launch_row (c := c.code) row
    exact ⟨s, here, caller, phase⟩
  refine launchesSeparate_of_runs (fun m₀ f launching => ?_) (fun m₀ f launching => ?_) facts widened
  · obtain ⟨s, here, caller, phase⟩ := site m₀ f launching
    obtain ⟨⟨ms, view, _⟩, _⟩ := members f.point s here caller phase
    exact ⟨ms, view⟩
  · obtain ⟨s, here, caller, phase⟩ := site m₀ f launching
    exact own7 f.point s here caller phase

-- The axioms the theorem depends on, printed where it is built.
#print axioms launchesSeparate

end Kernel
