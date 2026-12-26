import Whitefoot.SourceLaunches
import Whitefoot.ViewsProof.DuringCall
import Whitefoot.ViewsProof.PositionWords

/-!
# What the judges separate at a launch is apart (part L12)

`launchesSeparate` proves the part of chapter 12's race statement that speaks
of non-overlap (`LaunchesSeparate`) for the reading `launchDenotes`, from
conditions that a reader's judges, states and views meet (`LaunchPlaces.lean`).
All the places of a site are read at one launching machine, so the proof is
OWN-7's judgment in that machine's store
(`ViewsProof.locationsApart_duringCall`).

`launchWordsApart` proves for the same reading that no place one member's
view writes overlaps a word another member reads to find a place
(`PositionReadsApart`).
-/

namespace Kernel

variable {C P Q T : Type} [Code C P] [DecidableEq T] {env : Env} {J : Judges Q}

/-- What two places select at a launch is apart, where the judges separate
them. -/
private theorem selected_apart {c : C} {r : LaunchReading P Q T} (facts : LaunchFactsHold c env J r)
    (widened : WidenedApartHolds c env J r) {m₀ : Machine P} {f : Frame P} (launching : LaunchingAt c env m₀ f)
    (own7 : SeparatesAt J r f.point) {l l' : Loc T} (pair : r.Separated J f.point l l')
    (sl : r.Stands m₀ f l.duringCall) (sl' : r.Stands m₀ f l'.duringCall) {x y : Sel}
    (ex : l.duringCall.select (r.states f.point).tc (r.val m₀ f) m₀.store f.act (r.targets m₀ f) = some x)
    (ey : l'.duringCall.select (r.states f.point).tc (r.val m₀ f) m₀.store f.act (r.targets m₀ f) = some y) :
    x.Apart y := by
  have F := facts _ _ launching
  refine ViewsProof.locationsApart_duringCall F.cells F.answers F.references (own7 l l' pair)
    (fun answered => ?_) sl.held sl'.held sl.target sl'.target ex ey
  by_cases same : comparedPaths l.duringCall l'.duringCall = comparedPaths l l'
  · rw [same]
    exact F.apart l l' pair answered sl sl'
  · exact widened _ _ launching l l' pair answered same sl sl'

private theorem launching_of {c : C} {m m₀ : Machine P} {f : Frame P} {o : StrandId} {n : Nat}
    (L : Launched c env m o n m₀ f) : LaunchingAt c env m₀ f := by
  obtain ⟨st, members, cells, next, _, site, _⟩ := L.passed
  exact ⟨L.reached, L.raceFree, st, members, cells, next, site⟩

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
  have launching := launching_of L
  have proved : J.separate p q = .proved := by
    rcases says with h | ⟨_, _, _, _, view, _⟩
    · exact h
    · obtain ⟨ms, run⟩ := runs _ _ launching
      unfold viewsAt at view
      rw [LaunchViews.launched_point L] at view
      cases run.symm.trans view
  exact (selected_apart facts widened launching (own7 _ _ launching)
    ⟨k, k', p, q, ne, lp, lq, proved, el, el'⟩ sl sl' ex ey).1 x px y qy

/-- No place a member's view writes overlaps a word another member's reads
find their places through, at any launch of a run of statements, whether or
not the site accumulates a cell. A write over a word covers the storage the
word is of, and so what the other place selects there, or the base of its
range where it selects nothing: the judgment does not separate the two. -/
theorem launchWordsApart_of_runs {c : C} {r : LaunchReading P Q T}
    (runs : ∀ m₀ f, LaunchingAt c env m₀ f → ∃ ms, r.views f.point = .run ms)
    (own7 : ∀ m₀ f, LaunchingAt c env m₀ f → SeparatesAt J r f.point) (facts : LaunchFactsHold c env J r)
    (widened : WidenedApartHolds c env J r) (spared : WritesSpareWords c env r) :
    LaunchWordsApart c env J r.views (launchDenotes r) := by
  intro _ _ _ _ _ _
  refine ⟨fun o n k k' p q w y ne hw hy writes says => ?_, fun o n k p x w hx hw => ?_⟩
  · obtain ⟨launch, words⟩ := hw
    obtain ⟨_, stands⟩ := hy
    have L := launch.choose_spec
    have launching := launching_of L
    unfold viewsAt at writes says
    rw [LaunchViews.launched_point L] at writes says
    have notUnder := spared _ _ launching k k' p q w y words stands writes
    obtain ⟨lp, l, el, sl, ⟨selx, ex⟩, wl, reads, sel, esel, mem⟩ := words
    obtain ⟨lq, l', el', sl', sely, ey, qy⟩ := stands
    have proved : J.separate p q = .proved := by
      rcases says with h | ⟨_, _, _, view, _⟩
      · exact h
      · obtain ⟨ms, run⟩ := runs _ _ launching
        cases run.symm.trans view
    exact ViewsProof.word_apart (ViewsProof.wordOf sl.held sl.target ex reads esel mem)
      (selected_apart facts widened launching (own7 _ _ launching)
        ⟨k, k', p, q, ne, lp, lq, proved, el, el'⟩ sl sl' ex ey) qy notUnder
  · obtain ⟨_, _, l, el, sl, selx, ex, px⟩ := hx
    obtain ⟨_, _, l', el', _, _, wl, reads, sel, esel, mem⟩ := hw
    cases Option.some.inj (el.symm.trans el')
    exact (ViewsProof.wordOf sl.held sl.target ex reads esel mem).beside x px

private theorem site_of {c : Started SiteCode} {m₀ : Machine SourcePt} {f : Frame SourcePt}
    (launching : LaunchingAt c env m₀ f) : ∃ s, c.code.siteAt f.point = some s ∧ f.point.caller = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, row⟩ := launching
  obtain ⟨s, _, here, caller, _⟩ := SiteCode.launch_row (c := c.code) row
  exact ⟨s, here, caller⟩

private theorem runs_of {c : Started SiteCode} {views : SourcePt → SiteView Q}
    (members : ViewsHaveTheirMembers c.code J views) (m₀ : Machine SourcePt) (f : Frame SourcePt) (launching : LaunchingAt c env m₀ f) :
    ∃ ms, views f.point = .run ms := by
  obtain ⟨s, here, caller⟩ := site_of launching
  obtain ⟨⟨ms, view, _⟩, _⟩ := members f.point s here caller
  exact ⟨ms, view⟩

private theorem own7_of {c : Started SiteCode} {r : LaunchReading SourcePt Q T} (own7 : SeparatesAsOwn7 c.code J r)
    (m₀ : Machine SourcePt) (f : Frame SourcePt) (launching : LaunchingAt c env m₀ f) :
    SeparatesAt J r f.point := by
  obtain ⟨s, here, caller⟩ := site_of launching
  exact own7 f.point s here caller

/-- For a source's code with sites, whose views have their members, whatever
its entry receives. -/
theorem launchesSeparate {c : Started SiteCode} {r : LaunchReading SourcePt Q T}
    (members : ViewsHaveTheirMembers c.code J r.views) (own7 : SeparatesAsOwn7 c.code J r)
    (facts : LaunchFactsHold c env J r) (widened : WidenedApartHolds c env J r) :
    LaunchesSeparate c env J r.views (launchDenotes r) :=
  launchesSeparate_of_runs (runs_of members) (own7_of own7) facts widened

/-- `launchWordsApart_of_runs` for a source's code with sites. -/
theorem launchWordsApart {c : Started SiteCode} {r : LaunchReading SourcePt Q T}
    (members : ViewsHaveTheirMembers c.code J r.views) (own7 : SeparatesAsOwn7 c.code J r)
    (facts : LaunchFactsHold c env J r) (widened : WidenedApartHolds c env J r) (spared : WritesSpareWords c env r) :
    LaunchWordsApart c env J r.views (launchDenotes r) :=
  launchWordsApart_of_runs (runs_of members) (own7_of own7) facts widened spared

-- The axioms the theorems depend on, printed where they are built.
#print axioms launchesSeparate
#print axioms launchWordsApart

end Kernel
