import Fixtures.PendingContributions
import Fixtures.PendingEntry
import Fixtures.PendingLaunches
import Fixtures.PendingNames
import Fixtures.PendingPaths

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
  unfold contributesAt at ok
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

/-- The case's states give no answer of their own, so what separates two paths
of a call is the row's. -/
theorem calls_judged (n : Machine SourcePt) : CallsJudgedTrulyAt termCode env prog real n :=
  fun _ _ _ fn i f _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sep =>
    ⟨((real.states fn i).withRow f.boundary).pr,
      fun _ yes => ⟨yes, fun no => by cases (show false = true from own_answer (o := real.states fn i) no yes)⟩, sep⟩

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
  answers n _ := calls_judged (ms n)
  passes n _ := members_pass n
  shut n _ := states_shut n
  listed := contributions
  align j st g members cells next y k L _ := by
    obtain ⟨turn, _, at_⟩ := site_turn L.begins.lt L.site
    exact comparison turn at_

/-- Every activation in use, `put`'s among them, keeps what it was passed. -/
theorem keeps {u : Nat} (le : u ≤ 16) {act : ActId} (used : InUse termCode env ms u act) :
    ActivationKeepsArguments termCode env prog real ms u act :=
  inputs.keeps cut endpoint.rows launch_supply (siteCode_separatesAsOwn7 termCode env) u le act used

theorem put_runs : ∀ t < 17, 13 ≤ t → ((ms t).strand? [2, 0]).any (fun st => st.mode matches .run && st.pending.isEmpty &&
    st.frames.head?.any fun fr => fr.act == ([2, 0], 1) && real.site fr.point == some ("put", 0)) = true := by
  decide +kernel

theorem put_open : ∀ t < 17, 13 ≤ t → (ms t).ended.isNone = true := by decide +kernel

/-- The frame of `put` runs at its first node from the turn that enters it.
The turn is a variable here and below, so that no step of the proof evaluates a
machine. -/
theorem put_frame {t : Nat} (le : t ≤ 16) (from_ : 13 ≤ t) : ∃ sp fr, RunningFrame termCode env (ms t) [2, 0] sp fr ∧
    fr.act = ([2, 0], 1) ∧ AtNode prog real fr.point "put" 0 putF putBody := by
  obtain ⟨sp, look, here⟩ := (Option.any_eq_true _ _).mp (put_runs t (Nat.lt_succ_of_le le) from_)
  simp only [Bool.and_eq_true] at here
  obtain ⟨⟨mode, pending⟩, here⟩ := here
  obtain ⟨fr, first, here⟩ := (Option.any_eq_true _ _).mp here
  obtain ⟨is, site⟩ := Bool.and_eq_true_iff.mp here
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
  exact ⟨sp, fr, ⟨reached le, Option.isNone_iff_eq_none.mp (put_open t (Nat.lt_succ_of_le le) from_), look,
    List.isEmpty_iff.mp pending, mode, rest, frames⟩, eq_of_beq is, eq_of_beq site, by kernel_rfl, rfl⟩

theorem put_used {t : Nat} (le : t ≤ 16) (from_ : 13 ≤ t) : InUse termCode env ms t ([2, 0], 1) := by
  obtain ⟨sp, fr, run, is, _⟩ := put_frame le from_
  obtain ⟨hy, hf⟩ := running_mem run
  refine ⟨sp, hy, fr, hf, ?_⟩
  rw [is]
  exact .self

/-- What `keeps` says of the call of `put` begun at turn `j`, read at turn `u`. -/
theorem element_kept {j t u : Nat} (le : u ≤ 16) (before : j < t) (upto : t ≤ u) (from_ : 13 ≤ t) {st : Strand SourcePt}
    {g : Frame SourcePt} (begins : BeginsAt termCode env (ms j) [2, 0] st g (ms (j + 1)) ([2, 0], 1))
    (caller : AtNode prog real g.point "work" 7 workF workBody)
    (holds : rootSel (ms t).store ([2, 0], 1) (.refParam "s") = some (.one slotAt)) :
    real.StillSelects (ms j) g "work" 7 (ms u).store (Pending.at_ "a") (.one slotAt) := by
  obtain ⟨sp, fr, run, is, node⟩ := put_frame (Nat.le_trans upto le) from_
  have kept := (keeps le (put_used le (Nat.le_trans from_ upto)) t [2, 0] sp fr "put" 0 putF putBody upto run is node).1
    j [2, 0] st g "work" 7 workF workBody putSite (by rw [is]; exact begins) before caller rfl rfl
  obtain ⟨_, ch, passed, all⟩ := kept
  have cover : (true, (⟨.refParam "s", []⟩ : CodePath)) ∈ comparedCovers putF.boundary := by decide +kernel
  have still := (all true _ "s" (.one slotAt) cover rfl (by rw [is]; exact holds)).2.2
    (.inl ⟨writes "s", List.mem_singleton.mpr rfl, rfl⟩)
  have only := (passed "s" [Pending.at_ "a"] rfl).1
  rw [List.mem_singleton.mp only] at still
  exact still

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
  obtain ⟨st, g, begins, _, caller, _⟩ := entry_begins
  exact ⟨st, g, begins, element_kept (j := 12) (t := 13) (u := 16) (by decide) (by decide) (by decide) (by decide)
    begins caller put_passed⟩

#print axioms argument_kept
#print axioms inputs

end MemberProbe.CopyCases.Pending
