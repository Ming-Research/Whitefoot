import Fixtures.PendingViews

/-! # What each launch of the pending case compares

Every pair of places the judgment separates is checked at the launch that makes
the comparison: the answers it was given hold there, and the row's separation of
two parameters is of two arrays. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites CallProof

attribute [local instance] SourceNaming.naming

set_option maxHeartbeats 0 in
theorem launches_ok : ∀ j ∈ launches, launchOk j = true := by decide +kernel

structure LaunchFacts (j : Nat) (g : Frame SourcePt) : Prop where
  outside : inAtomicBody termCode.code.base.source g.point = false
  formed : heldWellFormed (launchStore (ms j) g) g.act = true
  offsets : ∀ k < 2, ∀ p, (shown g.point).Lists k p → offsetsOk j k p = true
  pairs : ∀ k < 2, ∀ k' < 2, k ≠ k' → ∀ p q, (shown g.point).Lists k p → (shown g.point).Lists k' q →
    pairOk j k k' g p q = true

theorem places_of {g : Frame SourcePt} {k : Nat} {p : SitePlace} (h : (shown g.point).Lists k p) : p ∈ placesOf g k := by
  obtain ⟨u, mem, place⟩ := h
  exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨u, mem, place⟩)

theorem launch_facts {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g) :
    LaunchFacts j g := by
  have ok := launches_ok j mem
  unfold launchOk at ok
  rw [at_] at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨outside, formed⟩, all⟩ := ok
  have member : ∀ k < 2, k ∈ [0, 1] := by decide
  have one : ∀ k < 2, ∀ p, (shown g.point).Lists k p → _ := fun k lt p h =>
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp all k (member k lt)) p (places_of h))
  refine ⟨outside, formed, fun k lt p h => (one k lt p h).1, fun k lt k' lt' ne p q hp hq => ?_⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (one k lt p hp).2 k' (member k' lt')) with same | ok
  · exact absurd (eq_of_beq same) ne
  · exact List.all_eq_true.mp ok q (places_of hq)

/-- What a pair the judgment separates at a launch is. -/
structure PairFacts (j k k' : Nat) (g : Frame SourcePt) (p q : SitePlace) (v v' : Valuation) : Prop where
  never : siteNever reader none p q = false
  same : termCode.code.same p q = []
  answers : ∀ x : Query String, x.isApart = false → siteAnswers reader none p q x = true →
    ∀ (tc : TypeCells String) (st : Store) (act : ActId), x.holds tc (joinSides v v') st act = true
  judged : judgeLoc cellsOf (siteAnswers reader none p q) (p.loc.mapSyms (siteSide [] false))
    (q.loc.mapSyms (siteSide [] true)) = .disjoint
  apart : rowSeparates termCode.code.base.source p q = true →
    (∀ wide : Bool, startApart (launchStore (ms j) g) g.act
      (comparedPaths ((if wide then p.loc.duringCall else p.loc).mapSyms (siteSide [] false))
        ((if wide then q.loc.duringCall else q.loc).mapSyms (siteSide [] true))) = true) ∧
    ∀ fn i f b, AtNode prog real g.point fn i f b →
      rowApart f.boundary (real.states fn i)
        (comparedPaths (p.loc.mapSyms (siteSide [] false)) (q.loc.mapSyms (siteSide [] true))).1
        (comparedPaths (p.loc.mapSyms (siteSide [] false)) (q.loc.mapSyms (siteSide [] true))).2 = true

theorem pair_facts {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g)
    {p q : SitePlace} {ask : Option (List Stated)} {l l' : Loc String} {v v' : Valuation}
    (h : view.Compared judgesOfCase (ms j) g p q ask l l' v v') :
    ask = none ∧ l = p.loc ∧ l' = q.loc ∧ ∃ k k', PairFacts j k k' g p q v v' := by
  obtain ⟨k, k', ⟨ne, first, second, asked, hl, hl'⟩, value, value'⟩ := h
  have F := launch_facts mem at_
  have in_ : ∀ {k : Nat} {q : SitePlace} {v : Valuation}, SiteValue termCode env (ms j) g k q v → k < 2 := by
    intro k q v h
    obtain ⟨_, _, _, _, _, starts_, _⟩ := h
    exact (member_starts mem at_ starts_).2.1
  have lt := in_ value
  have lt' := in_ value'
  have none_ : ask = none := by
    cases ask with
    | none => rfl
    | some rels =>
      obtain ⟨_, c, _, cert, _⟩ := asked
      have point : (g.point, 2) ∈ launchPts := List.mem_filterMap.mpr ⟨j, mem, by rw [at_]; rfl⟩
      have ok := views_ok _ point
      unfold viewOk at ok
      simp only [Bool.and_eq_true] at ok
      have cert : shown g.point = .certified c := cert
      have no := ok.1.2
      rw [cert] at no
      cases no
  subst none_
  have sep : judgesOfCase.separate p q = .proved := asked
  obtain ⟨small, num⟩ := value_known mem at_ (F.offsets k lt p first) value
  obtain ⟨small', num'⟩ := value_known mem at_ (F.offsets k' lt' q second) value'
  have ok := F.pairs k lt k' lt' ne p q first second
  unfold pairOk at ok
  simp only [sep, bne_self_eq_false, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨never, same⟩, answers⟩, judged⟩, row⟩ := ok
  refine ⟨rfl, (Option.some.inj hl).symm, (Option.some.inj hl').symm, k, k', never, List.isEmpty_iff.mp same,
    fun x plain yes tc st act => ?_, eq_of_beq judged, fun sepRow => ?_⟩
  · have one := List.all_eq_true.mp answers x (query_known small small' plain yes)
    rw [yes, Bool.not_true, Bool.or_false] at one
    exact told_holds num num' one tc st act
  · rw [sepRow, Bool.not_true, Bool.false_or] at row
    simp only [Bool.and_eq_true] at row
    obtain ⟨⟨near, far⟩, rowed⟩ := row
    refine ⟨fun wide => by cases wide; exact near; exact far, fun fn i f b node => ?_⟩
    rw [node.site] at rowed
    obtain ⟨f', hf, rowed⟩ := (Option.any_eq_true _ _).mp rowed
    obtain rfl := Option.some.inj (hf.symm.trans node.fn)
    exact rowed

/-! ## The facts of a launch -/

theorem store_is {j : Nat} {g : Frame SourcePt} (outside : inAtomicBody termCode.code.base.source g.point = false) :
    view.store (ms j) g = launchStore (ms j) g := by
  change siteStore termCode.code.base.source _ (ms j) g = _
  simp [siteStore, outside]

theorem view_launch {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g) :
    LaunchFactsHoldAt judgesOfCase view (ms j) g := by
  have F := launch_facts mem at_
  refine siteCode_launchFactsAt (fun p q ask l l' v v' compared => ?_) (fun p q ask l l' v v' compared row _ _ wide => ?_)
    F.formed
  · obtain ⟨rfl, rfl, rfl, k, k', H⟩ := pair_facts mem at_ compared
    refine ⟨fun x plain yes => H.answers x plain yes _ _ _, fun i i' found => ?_, H.never⟩
    rw [H.same] at found
    cases found
  · obtain ⟨rfl, rfl, rfl, k, k', H⟩ := pair_facts mem at_ compared
    have ok := (H.apart row).1 wide
    dsimp only
    rw [H.same]
    show Query.holds siteCells _ (view.store (ms j) g) g.act _ = true
    rw [store_is F.outside]
    exact start_apart ok _

theorem launch_supply : RunLaunchFacts termCode env judgesOfCase view ms 16 where
  cells j lt _ st g members cells next site _ i cl found := by
    obtain ⟨rfl, _⟩ := site_known (reached (Nat.le_of_lt lt)) (FiniteRun.onward run_to (Nat.le_of_lt lt) (Nat.le_refl _)) site
    cases i <;> cases found
  facts j g lt launch := by
    obtain ⟨st, members, cells, next, site⟩ := launch.site
    obtain ⟨mem, _, at_⟩ := site_turn lt site
    exact view_launch mem at_

section
attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt

theorem comparison {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g) :
    ComparisonAt prog real judgesOfCase view (ms j) g := by
  intro fn i f b node p q ask l l' v v' compared
  obtain ⟨rfl, rfl, rfl, k, k', H⟩ := pair_facts mem at_ compared
  have side : view.side p q = siteSide [] := by
    show siteSide (termCode.code.same p q) = _
    rw [H.same]
  dsimp only
  rw [side]
  refine ⟨fun _ => H.judged, fun x plain yes _ => H.answers x plain yes _ _ _, fun yes => (H.apart yes).2 fn i f b node,
    fun mode cv name ts cover _ res => ?_⟩
  have whole : ∀ f ∈ prog, (comparedCovers f.boundary).all (fun c => c.2.steps.isEmpty) = true := by decide +kernel
  have empty : cv.steps = [] := List.isEmpty_iff.mp
    (List.all_eq_true.mp (whole f (List.mem_of_find?_eq_some node.fn)) _ cover)
  have eq := (StepwisePaths.exactly_some (show StepwisePaths.exactly placed cv = _ from res)).2
  have steps : ts = cv.steps.map placed := congrArg RPlace.steps (Loc.path.inj eq)
  rw [steps, empty]
  rfl

end

end MemberProbe.CopyCases.Pending
