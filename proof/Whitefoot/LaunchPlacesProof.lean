import Whitefoot.SourceLaunches
import Whitefoot.ViewsProof.DuringCall
import Whitefoot.ViewsProof.PositionWords

/-!
# What the judges separate at a launch is apart (part L12)

`launchesSeparate` proves the part of chapter 12's race statement that speaks
of non-overlap (`LaunchesSeparate`) for the reading `launchDenotes`, from
conditions that a reader's judges, answers and views meet (`LaunchPlaces.lean`).
The containers of all the places of a site are selected at one launching
machine, and each member's symbols are renamed apart from the other's, so the
proof is OWN-7's judgment in that machine's store under one valuation
(`ViewsProof.locationsApart_duringCall`).

`launchWordsApart` proves for the same reading that no place one member's
view writes overlaps a word another member reads to find a place
(`PositionReadsApart`).
-/

namespace Kernel

variable {C P Q T : Type} [Code C P] [DecidableEq T] {env : Env} {J : Judges Q}

/-- What two places select at a launch is apart, each read under its own
member's values, where the judges separate them. -/
private theorem selected_apart {r : LaunchReading P Q T} {m₀ : Machine P} {f : Frame P}
    (F : LaunchFactsHoldAt J r m₀ f) (widened : WidenedApartHoldsAt J r m₀ f) (own7 : SeparatesAt J r f.point)
    {k k' : Nat} {p q : Q} {ask : Option (List Stated)} {l l' : Loc T} {v v' : Valuation}
    (pair : r.Pair J f.point k k' p q ask l l') (hv : r.value m₀ f k p v) (hv' : r.value m₀ f k' q v')
    (sl : r.Stands m₀ f v l.duringCall) (sl' : r.Stands m₀ f v' l'.duringCall) {x y : Sel}
    (ex : l.duringCall.select (r.cells f.point) v (r.store m₀ f) f.act (r.targets m₀ f) = some x)
    (ey : l'.duringCall.select (r.cells f.point) v' (r.store m₀ f) f.act (r.targets m₀ f) = some y) :
    x.Apart y := by
  have compared : r.Compared J m₀ f p q ask l l' v v' := ⟨k, k', pair, hv, hv'⟩
  obtain ⟨left, right⟩ := F.joins _ _ _ _ _ _ _ compared
  refine ViewsProof.locationsApart_duringCall (val := r.joined v v') (targets := r.targets m₀ f) F.cells
    (F.answers _ _ _ _ _ _ _ compared) F.references (own7 _ _ _ _ _ _ _ pair) (fun answered => ?_) ?_ ?_ ?_ ?_
    (x := x) (y := y) ?_ ?_
  · by_cases same : comparedPaths (l.mapSyms (r.side false)).duringCall (l'.mapSyms (r.side true)).duringCall =
        comparedPaths (l.mapSyms (r.side false)) (l'.mapSyms (r.side true))
    · rw [same]
      exact F.apart _ _ _ _ _ _ _ compared answered sl sl'
    · exact widened _ _ _ _ _ _ _ compared answered same sl sl'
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

private theorem launching_of {c : C} {m m₀ : Machine P} {f : Frame P} {o : StrandId} {n : Nat}
    (L : Launched c env m o n m₀ f) : LaunchingAt c env m₀ f := by
  obtain ⟨st, members, cells, next, _, site, _⟩ := L.passed
  exact ⟨L.reached, L.raceFree, st, members, cells, next, site⟩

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
  have launching := launching_of L
  have asked : ∃ ask, r.Asked J launch.choose.2.point k k' p q ask := by
    rcases says with h | ⟨lower, cl, b, rels, view, steps, h⟩
    · exact ⟨none, h⟩
    · unfold viewsAt at view
      rw [LaunchViews.launched_point L] at view
      exact ⟨some rels, lower, cl, b, view, steps, h⟩
  obtain ⟨ask, asked⟩ := asked
  refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp ?_ (r.keeps _ _ _ _ over)
  exact (selected_apart (facts _ _ launching) (widened _ _ launching) (own7 _ _ launching)
    ⟨ne, lp, lq, asked, el, el'⟩ hv hv' sl sl' ex ey).1 x px y qy

/-- No place a member's view writes overlaps a word another member's reads
find their places through, at any launch, whether or not the site accumulates
a cell. A write over a word covers the storage the word is of, and so what the
other place selects there, or the base of its range where it selects nothing:
the judgment does not separate the two. A certificate's relations separate the
pair in both orders, so the member whose place comes first in one is the lower
iteration. -/
theorem launchWordsApart_of {c : C} {r : LaunchReading P Q T}
    (own7 : ∀ m₀ f, LaunchingAt c env m₀ f → SeparatesAt J r f.point) (facts : LaunchFactsHold c env J r)
    (widened : WidenedApartHolds c env J r) (spared : WritesSpareWords c env r) :
    LaunchWordsApart c env J r.views (launchDenotes r) := by
  intro _ _ _ _ _ _
  refine ⟨fun o n k k' p q w y ne hw hy writes says => ?_, fun o n k p x w hf => ?_⟩
  · obtain ⟨launch, words⟩ := hw
    obtain ⟨_, stands⟩ := hy
    have L := launch.choose_spec
    have launching := launching_of L
    unfold viewsAt at writes says
    rw [LaunchViews.launched_point L] at writes says
    have notUnder := spared _ _ launching k k' p q w y words stands writes
    obtain ⟨lp, l, v, el, hv, sl, ⟨selx, ex⟩, wl, reads, sel, esel, w, mem, rfl⟩ := words
    obtain ⟨lq, l', v', el', hv', sl', sely, ey, y, qy, rfl⟩ := stands
    have F := facts _ _ launching
    have W := widened _ _ launching
    have own := own7 _ _ launching
    have apart : selx.Apart sely := by
      rcases says with h | ⟨cl, b, rels, view, steps, forth, back⟩
      · exact selected_apart F W own (ask := none) ⟨ne, lp, lq, h, el, el'⟩ hv hv' sl sl' ex ey
      · rcases Nat.lt_or_gt_of_ne ne with lower | upper
        · exact selected_apart F W own (ask := some rels) ⟨ne, lp, lq, ⟨lower, cl, b, view, steps, forth⟩, el, el'⟩
            hv hv' sl sl' ex ey
        · exact (selected_apart F W own (ask := some rels)
            ⟨ne.symm, lq, lp, ⟨upper, cl, b, view, steps, back⟩, el', el⟩ hv' hv sl' sl ey ex).swap
    have clear : w.covers y = false := by
      refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp notUnder ?_
      exact r.covers _ _ _ _ over
    refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp ?_ (r.keeps _ _ _ _ over)
    exact ViewsProof.word_apart (ViewsProof.wordOf sl.held sl.target ex reads esel mem) apart qy clear
  · obtain ⟨_, _, l, v, _, _, sl, ⟨selx, ex, x, px, rfl⟩, _, wl, reads, sel, esel, w, mem, rfl⟩ := hf
    refine Bool.eq_false_iff.mpr fun over => Bool.eq_false_iff.mp ?_ (r.keeps _ _ _ _ over)
    exact (ViewsProof.wordOf sl.held sl.target ex reads esel mem).beside x px

private theorem own7_of {c : Started SiteCode} {r : LaunchReading SourcePt Q T} (own7 : SeparatesAsOwn7 c.code J r)
    (m₀ : Machine SourcePt) (f : Frame SourcePt) (launching : LaunchingAt c env m₀ f) :
    SeparatesAt J r f.point := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, row⟩ := launching
  obtain ⟨s, here, _⟩ := SiteCode.launch_row (c := c.code) row
  exact own7 f.point s here

/-- For a source's code with sites, of whichever form. -/
theorem launchesSeparate {c : Started SiteCode} {r : LaunchReading SourcePt Q T} (own7 : SeparatesAsOwn7 c.code J r)
    (facts : LaunchFactsHold c env J r) (widened : WidenedApartHolds c env J r) :
    LaunchesSeparate c env J r.views (launchDenotes r) :=
  launchesSeparate_of (own7_of own7) facts widened

/-- `launchWordsApart_of` for a source's code with sites, of whichever form. -/
theorem launchWordsApart {c : Started SiteCode} {r : LaunchReading SourcePt Q T} (own7 : SeparatesAsOwn7 c.code J r)
    (facts : LaunchFactsHold c env J r) (widened : WidenedApartHolds c env J r)
    (spared : WritesSpareWords c env r) : LaunchWordsApart c env J r.views (launchDenotes r) :=
  launchWordsApart_of (own7_of own7) facts widened spared

-- The axioms the theorems depend on, printed where they are built.
#print axioms launchesSeparate
#print axioms launchWordsApart

end Kernel
