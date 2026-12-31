import Fixtures.PendingViews

/-! # What each launch of the pending case compares

Every pair of places the judgment separates is checked at the launch that makes
the comparison: the answers it was given hold there, and the row's separation of
two parameters is of two arrays. -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites CallProof

attribute [local instance] SourceNaming.naming

/-! ## The questions asked

The judge derives its answers from the states of the two members. They are the
same for all places accessed at one statement with the same offsets, so each
question is put once, for the statements and offsets of each launch. -/

def spotAt (fn : String) (path : List SoloMember) (depth : Nat) (here : SPos) (offsets : List SiteOffset) : SitePlace :=
  spot { place := ⟨.binding "", []⟩, offsets, fn, path, depth, here }

def offsetExpr : SiteOffset → Lean.Elab.Term.TermElabM Lean.Expr
  | .value root here => return Lean.mkApp2 (Lean.mkConst ``SiteOffset.value) (Lean.mkStrLit root) (natsExpr here)
  | _ => throwError "an offset that no statement reads"

def spotExpr (p : SitePlace) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let offsets ← p.offsets.mapM offsetExpr
  return Lean.mkApp5 (Lean.mkConst ``spotAt) (Lean.mkStrLit p.fn) (solosExpr p.path) (Lean.mkNatLit p.depth) (natsExpr p.here)
    (Probe.RowsRealized.listExpr (Lean.mkConst ``SiteOffset) offsets)

open Lean Elab Term in
/-- The statements and offsets of a member's places, as terms of their own. -/
elab "pending_spots% " j:num k:num : term => do
  return Probe.RowsRealized.listExpr (Lean.mkConst ``SitePlace) (← (spotsFound j.getNat k.getNat).mapM spotExpr)

def spots0 : List SitePlace := pending_spots% 0 0
def spots0' : List SitePlace := pending_spots% 0 1
def spots9 : List SitePlace := pending_spots% 9 0
def spots11 : List SitePlace := pending_spots% 11 0
def spots11' : List SitePlace := pending_spots% 11 1

/-- The statements and offsets of member `k` of the launch at turn `j`. The
loop's members have the same. -/
def spotsOf : Nat → Nat → List SitePlace
  | 0, 0 => spots0
  | 0, _ => spots0'
  | 9, _ => spots9
  | 11, 0 => spots11
  | 11, _ => spots11'
  | _, _ => []

/-- Two accesses that may both be made, of whose offsets, which have the values
`m` and `n`, nothing untrue is answered. -/
def quiet (m n : Nat) (s t : SitePlace) : Bool :=
  !siteNever reader none s t && queries.all fun x => told m n s t x || !siteAnswers reader none s t x

/-- The `i`th statement of either member beside each of the other's. -/
def quietAt (j i : Nat) : Bool := [(0, 1), (1, 0)].all fun (k, k') => match (spotsOf j k)[i]? with
  | none => true
  | some s => (spotsOf j k').all (quiet (numbers j k) (numbers j k') s)

-- One theorem each, so that none keeps the states of all the statements.
section
set_option maxHeartbeats 0
theorem quiet_0 : quietAt 0 0 = true := by decide +kernel
theorem quiet_9_0 : quietAt 9 0 = true := by decide +kernel
theorem quiet_9_1 : quietAt 9 1 = true := by decide +kernel
theorem quiet_9_2 : quietAt 9 2 = true := by decide +kernel
theorem quiet_9_3 : quietAt 9 3 = true := by decide +kernel
theorem quiet_11_0 : quietAt 11 0 = true := by decide +kernel
theorem quiet_11_1 : quietAt 11 1 = true := by decide +kernel
end

theorem no_more : [(0, 1), (9, 4), (11, 2)].all (fun e => [0, 1].all fun k => decide ((spotsOf e.1 k).length ≤ e.2)) = true := by
  decide +kernel

theorem all_quiet {j k k' : Nat} (mem : j ∈ launches) (lt : k < 2) (lt' : k' < 2) (ne : k ≠ k') {s t : SitePlace}
    (hs : s ∈ spotsOf j k) (ht : t ∈ spotsOf j k') : quiet (numbers j k) (numbers j k') s t = true := by
  obtain ⟨i, get⟩ := List.mem_iff_getElem?.mp hs
  have few : ∀ e ∈ [(0, 1), (9, 4), (11, 2)], ∀ k ∈ [0, 1], (spotsOf e.1 k).length ≤ e.2 := fun e he k hk =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp no_more e he) k hk)
  have in_ : k ∈ [0, 1] := (show ∀ k < 2, k ∈ [0, 1] by decide) k lt
  have small := (List.getElem?_eq_some_iff.mp get).1
  have ok : quietAt j i = true := by
    simp only [launches, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · have := few (0, 1) (by decide) k in_
      obtain rfl : i = 0 := by dsimp only at this; omega
      exact quiet_0
    · have := few (9, 4) (by decide) k in_
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by dsimp only at this; omega
      rcases this with rfl | rfl | rfl | rfl
      · exact quiet_9_0
      · exact quiet_9_1
      · exact quiet_9_2
      · exact quiet_9_3
    · have := few (11, 2) (by decide) k in_
      have : i = 0 ∨ i = 1 := by dsimp only at this; omega
      rcases this with rfl | rfl
      · exact quiet_11_0
      · exact quiet_11_1
  have pair : (k, k') ∈ [(0, 1), (1, 0)] := by
    have : (k = 0 ∧ k' = 1) ∨ (k = 1 ∧ k' = 0) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have one := List.all_eq_true.mp ok (k, k') pair
  dsimp only at one
  rw [get] at one
  exact List.all_eq_true.mp one t ht

/-! ## The places compared -/

def launchOk (j : Nat) : Bool := match head (ms j) (who j) with
  | none => false
  | some g => !inAtomicBody termCode.code.base.source g.point && heldWellFormed (launchStore (ms j) g) g.act &&
    [0, 1].all fun k => (placesOf g k).all fun p => (offsetsOk j k p && (spotsOf j k).contains (spot p)) &&
      [0, 1].all fun k' => k == k' || (placesOf g k').all (pairOk j g p)

set_option maxHeartbeats 0 in
theorem launches_ok : ∀ j ∈ launches, launchOk j = true := by decide +kernel

structure LaunchFacts (j : Nat) (g : Frame SourcePt) : Prop where
  outside : inAtomicBody termCode.code.base.source g.point = false
  formed : heldWellFormed (launchStore (ms j) g) g.act = true
  offsets : ∀ k < 2, ∀ p, (shown g.point).Lists k p → offsetsOk j k p = true ∧ spot p ∈ spotsOf j k
  pairs : ∀ k < 2, ∀ k' < 2, k ≠ k' → ∀ p q, (shown g.point).Lists k p → (shown g.point).Lists k' q →
    pairOk j g p q = true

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
  refine ⟨outside, formed, fun k lt p h => ?_, fun k lt k' lt' ne p q hp hq => ?_⟩
  · obtain ⟨read, here⟩ := Bool.and_eq_true_iff.mp (one k lt p h).1
    exact ⟨read, List.contains_iff_mem.mp here⟩
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (one k lt p hp).2 k' (member k' lt')) with same | ok
  · exact absurd (eq_of_beq same) ne
  · exact List.all_eq_true.mp ok q (places_of hq)

/-- What a pair the judgment separates at a launch is. -/
structure PairFacts (j k k' : Nat) (g : Frame SourcePt) (p q : SitePlace) (v v' : Valuation) : Prop where
  never : siteNever reader none p q = false
  same : termCode.code.same p q = []
  answers : ∀ x : Query String, x.isApart = false → siteAnswers reader none p q x = true →
    ∀ (tc : TypeCells String) (st : Store) (act : ActId), x.holds tc (joinSides v v') st act = true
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
  obtain ⟨read, here⟩ := F.offsets k lt p first
  obtain ⟨read', here'⟩ := F.offsets k' lt' q second
  obtain ⟨small, num⟩ := value_known mem at_ read value
  obtain ⟨small', num'⟩ := value_known mem at_ read' value'
  have ok := F.pairs k lt k' lt' ne p q first second
  unfold pairOk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨plain_, row⟩ := ok
  have same : termCode.code.same p q = [] := by
    unfold SiteCode.same sameOffsets
    rw [ite_eq_right (Bool.eq_false_iff.mp ((Bool.not_eq_true' _).mp plain_))]
  obtain ⟨never, answers⟩ := Bool.and_eq_true_iff.mp (all_quiet mem lt lt' ne here here')
  refine ⟨rfl, (Option.some.inj hl).symm, (Option.some.inj hl').symm, k, k', ?_, same,
    fun x plain yes tc st act => ?_, fun sepRow => ?_⟩
  · rw [never_spot]
    exact (Bool.not_eq_true' _).mp never
  · rw [answers_spot reader p q plain] at yes
    have one := List.all_eq_true.mp answers x (query_known (p := spot p) (q := spot q) small small' plain yes)
    rw [yes, Bool.not_true, Bool.or_false] at one
    exact told_holds (p := spot p) (q := spot q) num num' one tc st act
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

/-- The two tables of cells differ in which types have copy, which no judgment
of two places reads. -/
theorem judge_cells {ans : Query String → Bool} (a b : Loc String) : judgeLoc cellsOf ans a b = judgeLoc siteCells ans a b := by
  have step : ∀ base a b, stepJudge cellsOf ans base a b = stepJudge siteCells ans base a b := fun _ _ _ => rfl
  have steps : ∀ as bs base same, judgeSteps cellsOf ans base as bs same = judgeSteps siteCells ans base as bs same := by
    intro as
    induction as with
    | nil => intro bs _ _; cases bs <;> rfl
    | cons a as ih =>
      intro bs base same
      cases bs with
      | nil => rfl
      | cons b bs => simp only [judgeSteps, step, ih]
  have one : ∀ p q, judge cellsOf ans p q = judge siteCells ans p q := by
    intro p q
    simp only [judge, steps]
  have before : ∀ p q, separatedBefore cellsOf ans p q = separatedBefore siteCells ans p q := by
    intro p q
    simp only [separatedBefore, one]
  cases a <;> cases b <;> simp only [judgeLoc, one, before, steps]

theorem comparison {j : Nat} (mem : j ∈ launches) {g : Frame SourcePt} (at_ : head (ms j) (who j) = some g) :
    ComparisonAt prog real judgesOfCase view (ms j) g := by
  intro fn i f b node p q ask l l' v v' compared
  obtain ⟨rfl, rfl, rfl, k, k', H⟩ := pair_facts mem at_ compared
  have side : view.side p q = siteSide [] := by
    show siteSide (termCode.code.same p q) = _
    rw [H.same]
  dsimp only
  rw [side]
  refine ⟨fun yes => (judge_cells _ _).trans yes, fun x plain yes _ => H.answers x plain yes _ _ _, fun yes => (H.apart yes).2 fn i f b node,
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
