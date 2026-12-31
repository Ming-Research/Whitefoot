import Fixtures.PendingNames
import Fixtures.PendingPaths
import Fixtures.PendingViews

/-! # A call keeps its argument beside an assignment that ran first [PAR-1, PAR-4]

`MixedInputs.keeps` applied to one execution. The loop overlaps its iterations,
and the first of them overlaps a call of `put` with an assignment. The call has
entered, the assignment has written the other array, and `put` has made no
access through its parameter. The access it has yet to make is read from the
declaration at each launch (`contributions`), and the comparison there is what
keeps the argument (`argument_kept`). -/

namespace MemberProbe.CopyCases.Pending

open Kernel DerivedSites CallProof

attribute [local instance] SourceNaming.naming
attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt

/-! ## What the members contribute -/

/-- Whether access `a` declares, for member `k` of the site turn `j` launches,
the contribution `x` that frame `fr` makes at turn `t`. -/
def declaresAt (j k t : Nat) (fr : Frame SourcePt) (x : PathAccess) (a : FootAccess SitePlace) : Bool :=
  !a.own && a.use.cell?.isNone && (!x.write || a.use.writes) && a.place.any fun q =>
    q.current.isNone && q.place == ⟨x.path.root, x.path.steps.map placed⟩ &&
      offsetOK termCode env (ms (j + 1)) (strandOf j k) q (indexAt (ms t) fr)

/-- A name of the member's own is private to it. Any other contribution is one
the member's view declares. -/
def contributionOk (j k t : Nat) (accesses : List (FootAccess SitePlace)) (fr : Frame SourcePt) (x : PathAccess) : Bool :=
  (match x.path.root with
    | .binding name => fr.home name == (strandOf j k, 0)
    | _ => false) || accesses.any (declaresAt j k t fr x)

/-- Whether a frame may be below a member through launches alone. -/
def belowMember (j k : Nat) (fr : Frame SourcePt) : Bool := (strandOf j k).isPrefixOf fr.act.1 && fr.act.2 == 0

def frameContributes (accesses : List (FootAccess SitePlace)) (j k t : Nat) (fr : Frame SourcePt) : Bool :=
  match real.site fr.point with
  | none => true
  | some (fn, i) => (nodeContributes prog (bodyOf fn) i).all (contributionOk j k t accesses fr)

/-- The check with the accesses of each member's view given. -/
def contributesWith (view : SourcePt → Nat → List (FootAccess SitePlace)) (j : Nat) : Bool :=
  match head (ms j) (who j) with
  | none => false
  | some g => [0, 1].all fun k => (List.range 17).all fun t => decide (t ≤ j) || (ms t).strands.all fun st =>
      match st.frames.head? with
      | none => true
      | some fr => !belowMember j k fr || frameContributes (view g.point k) j k t fr

def declared (pt : SourcePt) (k : Nat) : List (FootAccess SitePlace) := ((shown pt).member k).accesses

-- TEMPORARY
#eval show IO Unit from do
  for j in launches do
    let some g := head (ms j) (who j) | IO.println s!"no head {j}"
    for k in [0, 1] do
      for t in List.range 17 do
        if t ≤ j then continue
        for st in (ms t).strands do
          let some fr := st.frames.head? | continue
          if belowMember j k fr then
            let some (fn, i) := real.site fr.point | continue
            for x in nodeContributes prog (bodyOf fn) i do
              unless contributionOk j k t (declared g.point k) fr x do
                IO.println s!"undeclared {j} {k} {t} {fn} {i} {repr x.path} {x.write} index {indexAt (ms t) fr}"
                for a in declared g.point k do
                  IO.println s!"   {repr (a.place.map (·.place))} own {a.own} w {a.use.writes} offset {a.place.map fun q => offsetOK termCode env (ms (j + 1)) (strandOf j k) q (indexAt (ms t) fr)}"

set_option maxHeartbeats 0 in
theorem contributes : ∀ j ∈ launches, contributesWith declared j = true := by decide +kernel

theorem launches_below : ∀ e ∈ news, (e.1 = 0 ∨ e.1 = 9 ∨ e.1 = 11) →
    e.2.2.2 = 0 ∧ e.2.1.1.isPrefixOf e.2.2.1 = true := by decide +kernel

theorem launch_only {n : Nat} (le : n ≤ 16) {y : StrandId} {d : ActId}
    (h : LaunchOnly prog real termCode env ms n (y, 0) d) : y <+: d.1 ∧ d.2 = 0 := by
  induction h with
  | self => exact ⟨List.prefix_refl _, rfl⟩
  | step _ begins lt node none_ ih =>
    have lt := Nat.lt_of_lt_of_le lt le
    obtain ⟨zero, below⟩ := launches_below _ (begins_at begins lt).2.1 (launch_turn begins lt node none_)
    exact ⟨ih.1.trans (List.isPrefixOf_iff_prefix.mp below), zero⟩

theorem contributions (n : Nat) (lt : n < 16) : ContributionsAt prog termCode env real view ms n := by
  intro j st g members cells next y k L t s actor fr fn i f b x name loc jt tn run chain node mem root res
  have run_n : RunTo termCode env ms n := run_to.before (Nat.le_of_lt lt)
  have lj : j < 16 := Nat.lt_trans L.begins.lt lt
  obtain ⟨turn, _, at_⟩ := site_turn lj L.site
  obtain ⟨_, small, same⟩ := member_starts turn at_ (launch_starts run_n L)
  have ok := contributes j turn
  unfold contributesWith at ok
  rw [at_] at ok
  have member : ∀ k < 2, k ∈ [0, 1] := by decide
  obtain ⟨hy, hf⟩ := running_mem run
  have first : actor.frames.head? = some fr := by
    obtain ⟨_, _, _, _, _, _, frames⟩ := run
    rw [frames]
    rfl
  have one := List.all_eq_true.mp (List.all_eq_true.mp ok k.index (member _ small)) t
    (List.mem_range.mpr (by omega))
  rcases Bool.or_eq_true_iff.mp one with early | one
  · exact absurd (of_decide_eq_true early) (by omega)
  have one := List.all_eq_true.mp one actor hy
  rw [first] at one
  have one : (!belowMember j k.index fr || frameContributes (declared g.point k.index) j k.index t fr) = true := one
  obtain ⟨below, zero⟩ := launch_only (Nat.le_of_lt lt) chain
  have under : belowMember j k.index fr = true := by
    unfold belowMember
    rw [← same, zero, List.isPrefixOf_iff_prefix.mpr below]
    rfl
  rw [under, Bool.not_true, Bool.false_or] at one
  unfold frameContributes at one
  rw [node.site] at one
  rw [body_known node] at mem
  have one : contributionOk j k.index t (declared g.point k.index) fr x = true := List.all_eq_true.mp one x mem
  unfold contributionOk at one
  rcases Bool.or_eq_true_iff.mp one with private_ | one
  · exfalso
    rcases root with root | ⟨root, away⟩
    · rw [root] at private_
      cases private_
    · rw [root] at private_
      apply away
      rw [eq_of_beq private_, ← same]
      exact .self
  obtain ⟨a, listed, one⟩ := List.any_eq_true.mp one
  unfold declaresAt at one
  simp only [Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at one
  obtain ⟨⟨⟨external, ordinary⟩, writes⟩, one⟩ := one
  obtain ⟨q, place, one⟩ := (Option.any_eq_true _ _).mp one
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at one
  obtain ⟨⟨plain, path⟩, offset⟩ := one
  rw [← same] at offset
  refine ⟨a, listed, q, q.loc, fun _ => indexAt (ms t) fr, external, ordinary, fun yes => ?_, place, rfl,
    value_of_check run_n L offset, ?_⟩
  · rw [yes] at writes
    exact writes
  · have whole := (StepwisePaths.exactly_some (show StepwisePaths.exactly placed x.path = some loc from res)).2
    have there : q.loc = .path ⟨x.path.root, x.path.steps.map placed⟩ := by simp [SitePlace.loc, plain, path]
    rw [whole, there]
    exact ⟨rfl, rfl, rfl⟩

/-! ## The application -/

theorem inputs : MixedInputs prog termCode env real judgesOfCase view ms 16 where
  run := run_to
  laid := laid
  paths := resolved
  written := no_summary
  values := siteCode_startArgsAreValues _
  rows := stay_local
  names := names
  refs := references
  passed := passed_stand
  states := states_held
  entry := ⟨entryCall, made, changes⟩
  consts := consts
  cells _ _ := lawful
  formed := frames_held
  nodes n le := ⟨positionsOn run_to le (positions_kept _), states_missed _, states_apart _⟩
  answers n _ := callsJudgedTruly (answers_hold (ms n))
  passes n _ := members_pass n
  shut n _ := states_shut n
  listed := contributions
  align j st g members cells next y k L _ := by
    obtain ⟨turn, _, at_⟩ := site_turn L.begins.lt L.site
    exact comparison turn at_

/-- Every activation in use, `put`'s among them, keeps what it was passed. -/
theorem keeps {u : Nat} (le : u ≤ 16) {act : ActId} (used : InUse termCode env ms u act) :
    ActivationKeepsArguments termCode env prog real ms u act :=
  inputs.keeps cut endpoint launch_supply (siteCode_separatesAsOwn7 termCode env) u le act used

theorem put_runs : ∀ t < 17, 13 ≤ t → ((ms t).strand? [2, 0]).any (fun st => st.mode matches .run && st.pending.isEmpty &&
    st.frames.head?.any fun fr => fr.act == ([2, 0], 1) && real.site fr.point == some ("put", 0)) = true := by
  decide +kernel

/-- `put` has no access to the element it was passed. -/
theorem put_waits : ((ms 16).trace.toList.all fun e => e.strand != [2, 0] || match e.kind with
    | .access a => a.place.root != .binding ([], 0) "a@[0]"
    | _ => true) = true := by decide +kernel

/-- The assignment beside the call wrote its element of the other array. -/
theorem sibling_wrote : ((ms 16).trace.toList.any fun e => e.strand == [2, 1] && match e.kind with
    | .access a => a.writes && a.place == ⟨.binding ([], 0) "b@[1]", [3, 0]⟩
    | _ => false) = true := by decide +kernel

theorem put_passed : rootSel (ms 13).store ([2, 0], 1) (.refParam "s") = some (.one slotAt) :=
  ArgumentPathCases.Entry.one_of (by decide +kernel)

/-- After the assignment ran, the path the call was passed still selects the
element `put` was given, though `put` has made no access through it. -/
theorem argument_kept : ∃ st g, BeginsAt termCode env (ms 12) [2, 0] st g (ms 13) ([2, 0], 1) ∧
    real.StillSelects (ms 12) g "work" 7 (ms 16).store (Pending.at_ "a") (.one slotAt) := by
  obtain ⟨st, g, begins, _⟩ := begun_at (j := 12) (a := ([2, 0], 0)) (act := ([2, 0], 1)) (by decide)
  have begins : BeginsAt termCode env (ms 12) [2, 0] st g (ms 13) ([2, 0], 1) := begins
  refine ⟨st, g, begins, ?_⟩
  -- `put` runs at turn 13.
  have here := put_runs 13 (by decide) (Nat.le_refl _)
  obtain ⟨sp, look, here⟩ := (Option.any_eq_true _ _).mp here
  simp only [Bool.and_eq_true] at here
  obtain ⟨⟨mode, pending⟩, here⟩ := here
  obtain ⟨fr, first, here⟩ := (Option.any_eq_true _ _).mp here
  obtain ⟨is, site⟩ := Bool.and_eq_true_iff.mp here
  have is := eq_of_beq is
  have mode : sp.mode = .run := by
    cases h : sp.mode <;> rw [h] at mode <;> first
      | rfl
      | cases mode
  obtain ⟨rest, frames⟩ : ∃ rest, sp.frames = fr :: rest := by
    cases h : sp.frames with
    | nil =>
      rw [h] at first
      cases first
    | cons f rest =>
      rw [h] at first
      obtain rfl := Option.some.inj first
      exact ⟨rest, rfl⟩
  have open_ : (ms 13).ended = none := Option.isNone_iff_eq_none.mp (by decide +kernel)
  have run : RunningFrame termCode env (ms 13) [2, 0] sp fr :=
    ⟨reached (by decide), open_, look, List.isEmpty_iff.mp pending, mode, rest, frames⟩
  have node : AtNode prog real fr.point "put" 0 putF putBody := ⟨eq_of_beq site, by kernel_rfl, rfl⟩
  have there := put_runs 16 (by decide) (by decide)
  have used : InUse termCode env ms 16 ([2, 0], 1) := by
    obtain ⟨sp', look', here'⟩ := (Option.any_eq_true _ _).mp there
    simp only [Bool.and_eq_true] at here'
    obtain ⟨fr', first', here'⟩ := (Option.any_eq_true _ _).mp here'.2
    refine ⟨sp', List.mem_of_find?_eq_some look', fr', List.mem_of_head? first', ?_⟩
    rw [eq_of_beq (Bool.and_eq_true_iff.mp here').1]
    exact .self
  -- The step ran the call node.
  have caller : real.site g.point = some ("work", 7) := by
    cases passes_spec (begins_passes begins (FiniteRun.onward run_to (by decide) (Nat.le_refl _))) with
    | launch at_ none_ =>
      have calls : ((head (ms 12) (who 12)).any fun g => real.site g.point == some ("work", 7)) = true := by decide +kernel
      rw [(begins_at (j := 12) begins (by decide)).2.2] at calls
      exact eq_of_beq calls
    | put at_ _ _ _ => exact at_
    | work _ is _ _ _ => exact absurd is (by decide)
  have node' : AtNode prog real g.point "work" 7 workF workBody := ⟨caller, by kernel_rfl, rfl⟩
  have kept := (keeps (Nat.le_refl _) used 13 [2, 0] sp fr "put" 0 putF putBody (by decide) run is node).1
    12 [2, 0] st g "work" 7 workF workBody putSite (by rw [is]; exact begins) (by decide) node' rfl rfl
  obtain ⟨_, ch, passed, all⟩ := kept
  have cover : (true, (⟨.refParam "s", []⟩ : CodePath)) ∈ comparedCovers putF.boundary := by decide +kernel
  have still := (all true _ "s" (.one slotAt) cover rfl (by rw [is]; exact put_passed)).2.2
    (.inl ⟨writes "s", List.mem_singleton.mpr rfl, rfl⟩)
  have only := (passed "s" [Pending.at_ "a"] rfl).1
  rw [List.mem_singleton.mp only] at still
  exact still

/-! ## What the declaration is for

The same check of the same execution fails where the call's member declares
nothing, and where it declares the assignment's accesses instead of its own. -/

theorem undeclared_fails : contributesWith (fun pt k => if pt.pos == [0, 0, 0] && k == 0 then [] else declared pt k) 11 = false := by
  decide +kernel

theorem misattributed_fails : contributesWith (fun pt k => if pt.pos == [0, 0, 0] then declared pt 1 else declared pt k) 11 = false := by
  decide +kernel

#print axioms argument_kept
#print axioms inputs

end MemberProbe.CopyCases.Pending
