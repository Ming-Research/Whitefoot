import Fixtures.KernelRfl
import Fixtures.ParallelCaseRealizes
import Fixtures.RowsRealized
import Whitefoot.ViewsAgree

/-!
# Chapter 9's layout of the first parallel case

`real` places the points of the generated code of
`tests/conformance/cases/par1-pos-two-calls-write-two-bindings.wf`
(`ParallelCaseRealizes.lean`) at the nodes of chapter 9's bodies, a member's
call at its statement's node, and marks where its members execute and end. The
layout describes the same points as chapter 7's map (`runsAgree`), and the rows
keep the members at their points (`membersRealized`). A layout with no node for
a member's call does not agree with that map.
-/

namespace Probe.ParallelCaseRealizes.Views

open Kernel
open Probe.RowsRealized (sourceExpr)

/-! ## The layout -/

/-- The nodes of `main` and `store` by name. -/
def layout : List (SourcePt × String × Nat) :=
  let m := fun (pos : SPos) (phase : Nat) => ({ fn := "main", pos, phase } : SourcePt)
  let s := fun (pos : SPos) (phase : Nat) => ({ fn := "store", pos, phase } : SourcePt)
  [(m [0] 0, "main", 0), (m [1] 0, "main", 1), (m [2] 0, "main", 2), (member [2] 0, "main", 3),
   (member [3] 0, "main", 4), (m [4] 0, "main", 5), (m [5] 0, "main", 6), (m [5, 0, 0] 0, "main", 7),
   (m [5, 0, 0] 4, "main", 8), (m [6] 0, "main", 9), (m [6] 4, "main", 10), (s [0] 0, "store", 0),
   (s [1] 0, "store", 1), (s [1] 4, "store", 2)]

/-- Whether a point is of one of the case's two members, at a phase. -/
def isMember (pt : SourcePt) (phase : Nat) : Bool :=
  pt.fn == "main" && (pt.pos == [2] || pt.pos == [3]) && pt.phase == phase && pt.callAct?.isSome

def real : Realization String SourcePt where
  site pt := (layout.find? (·.1 == key pt)).map (·.2)
  entry n :=
    if n = "main" then some { fn := "main", pos := [0] }
    else if n = "store" then some { fn := "store", pos := [0] }
    else none
  inMember pt := if isMember pt 0 then some "main" else none
  memberEnd pt := if isMember pt discardPhase then some "main" else none
  states _ _ := { tc := firstCaseCells, pr := fun _ => false, resolve := fun _ => none, opened := [] }
  val _ _ := firstCaseValues
  variantOf _ _ := none
  okTag := 0
  errTag := 1

/-- Chapter 7's functions and nodes in chapter 9's numbering. -/
def views : ViewMap := ⟨fun k => if k = 0 then "main" else "store", fun _ j => j⟩

def named (x : Nat × Nat) : String × Nat := (views.name x.1, views.node x.1 x.2)

theorem layout_nodes : layout = nodes.map fun e => (e.1, named e.2) := by decide +kernel

theorem site_node (pt : SourcePt) : real.site pt = (nodeOf.node pt).map named := by
  show (layout.find? (·.1 == key pt)).map (·.2) = ((nodes.find? (·.1 == key pt)).map (·.2)).map named
  rw [layout_nodes, List.find?_map, Option.map_map, Option.map_map]
  rfl

/-- Both views describe one execution of the case. -/
theorem runsAgree : RunsAgree views nodeOf real fun _ _ => firstCaseValues := by
  refine ⟨fun pt fn j at_ => ?_, fun pt name i at_ => ?_, fun _ _ => rfl, ?_, ?_⟩
  · exact (site_node pt).trans (congrArg (Option.map named) at_)
  · obtain ⟨x, node, _⟩ := Option.map_eq_some_iff.mp ((site_node pt).symm.trans at_)
    exact ⟨x.1, x.2, node⟩
  · intro _ _ h
    cases h
  · intro _ _ h
    cases h

/-- A layout that gives a member's call no node is not of the same execution. -/
theorem unplaced : ¬ RunsAgree views nodeOf { real with site := fun pt => if isMember pt 0 then none else real.site pt }
    fun _ _ => firstCaseValues := by
  intro agree
  have placed := agree.site (member [2] 0) 0 3 (by decide +kernel)
  revert placed
  decide +kernel

/-! ## The rows over the source as a term -/

open Lean Elab Term in
/-- The source of the case, as a term. -/
elab "parallel_source%" : term => return sourceExpr overlapCaseSource

def src : Source := parallel_source%

theorem src_eq : overlapCaseSource = src := by kernel_rfl

/-- The code over that term. -/
def termCode : SiteCode := ⟨{ source := src, params }, overlapCaseSites⟩

theorem code_eq : code = termCode :=
  congrArg (fun s => (⟨{ source := s, params }, overlapCaseSites⟩ : SiteCode)) src_eq

/-! ## What `MembersRealized` asks of a row -/

/-- Whether a point is one at which a member of `fn` is. -/
def atMember (fn : String) (pt : SourcePt) : Bool := real.inMember pt == some fn || real.memberEnd pt == some fn

/-- What `MembersRealized` asks of a control at point `pt` of function `fn`. -/
def goesOn (fn : String) (pt : SourcePt) (ctl : Control SourcePt) : Bool :=
  ctl.memberEntries.all (atMember fn) &&
    match real.inMember pt with
    | some _ => !ctl.leaves && ctl.continuations.all (atMember fn)
    | none => ctl.continuations.all fun n => (real.inMember n).isNone && (real.memberEnd n).isNone

theorem memberPoint_of {fn : String} {pt : SourcePt} (h : atMember fn pt = true) : real.memberPoint fn pt :=
  (Bool.or_eq_true_iff.mp h).imp eq_of_beq eq_of_beq

theorem goesOn_sound {fn : String} {pt : SourcePt} {ctl : Control SourcePt} (h : goesOn fn pt ctl = true) :
    (∀ n ∈ ctl.memberEntries, real.memberPoint fn n) ∧
      (real.inMember pt = some fn → ctl.leaves = false ∧ ∀ n ∈ ctl.continuations, real.memberPoint fn n) ∧
      (real.inMember pt = none → ∀ n ∈ ctl.continuations, real.inMember n = none ∧ real.memberEnd n = none) := by
  obtain ⟨entries, next⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun n mem => memberPoint_of (List.all_eq_true.mp entries n mem), fun inside => ?_, fun outside => ?_⟩
  · rw [inside] at next
    obtain ⟨stays, all⟩ := Bool.and_eq_true_iff.mp next
    exact ⟨by simpa using stays, fun n mem => memberPoint_of (List.all_eq_true.mp all n mem)⟩
  · rw [outside] at next
    intro n mem
    obtain ⟨one, two⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp next n mem)
    exact ⟨Option.isNone_iff_eq_none.mp one, Option.isNone_iff_eq_none.mp two⟩

/-- Every way a row ends goes on as `goesOn` has it. -/
abbrev Goes (fn : String) (pt : SourcePt) (row : Row SourcePt) : Prop :=
  RowEnds (fun ctl => goesOn fn pt ctl = true) (fun _ => True) row

/-- The same of a row that reads nothing, by evaluation. -/
def goesStraight (fn : String) (pt : SourcePt) : Row SourcePt → Bool
  | .write _ _ next => goesStraight fn pt next
  | .finish ctl => goesOn fn pt ctl
  | _ => false

theorem goes_of_straight {fn : String} {pt : SourcePt} :
    ∀ {row : Row SourcePt}, goesStraight fn pt row = true → Goes fn pt row
  | .write p v _, h => .write p v _ (goes_of_straight h)
  | .finish c, h => .finish c h
  | .read .., h => nomatch (show false = true from h)
  | .consume .., h => nomatch (show false = true from h)
  | .claim .., h => nomatch (show false = true from h)
  | .outside _, h => nomatch (show false = true from h)

/-- The row at a point that reads nothing: the kernel evaluates it. -/
macro "straight_row" : tactic => `(tactic| exact goes_of_straight (by kernel_rfl))

theorem source_goes {fn : String} {pt : SourcePt} {act : ActId}
    (same : Code.rowAt termCode pt act = sourceRowOf params src posInfo pt act)
    (h : Goes fn pt (sourceRowOf params src posInfo pt act)) : Goes fn pt (Code.rowAt termCode pt act) := by
  rw [same]
  exact h

/-- The row at a point of the source that is no member's: each of its steps is
taken, and the kernel evaluates where each way ends. -/
macro "source_row" : tactic =>
  `(tactic| (
    rw [code_eq]
    refine source_goes (by kernel_rfl) ?_
    unfold Goes sourceRowOf sourceRowWith
    (repeat' row_step) <;> first
      | exact True.intro
      | (show goesOn _ _ _ = true; kernel_rfl)))

/-- `source_row` for a row that goes through a reference: each value read is
told apart by its kind first, so that the row's own steps say what is left of
the place. -/
macro "reference_row" : tactic =>
  `(tactic| (
    rw [code_eq]
    refine source_goes (by kernel_rfl) ?_
    unfold Goes sourceRowOf sourceRowWith
    (repeat' (row_step <;> try (rename_i h; cases (h : Held)))) <;> first
      | exact True.intro
      | (show goesOn _ _ _ = true; kernel_rfl)))

/-! ## Each point -/

theorem main_0 (act : ActId) : Goes "main" ⟨"main", [0], 0, none⟩
    (Code.rowAt code ⟨"main", [0], 0, none⟩ act) := by straight_row
theorem main_1 (act : ActId) : Goes "main" ⟨"main", [1], 0, none⟩
    (Code.rowAt code ⟨"main", [1], 0, none⟩ act) := by straight_row

/-- The launch of the group, whose members enter at their statements' points. -/
theorem main_2 (act : ActId) : Goes "main" ⟨"main", [2], 0, none⟩
    (Code.rowAt code ⟨"main", [2], 0, none⟩ act) := by straight_row

theorem member_2 (a act : ActId) : Goes "main" ⟨"main", [2], 0, some (.call a)⟩
    (Code.rowAt code ⟨"main", [2], 0, some (.call a)⟩ act) := by straight_row
theorem member_3 (a act : ActId) : Goes "main" ⟨"main", [3], 0, some (.call a)⟩
    (Code.rowAt code ⟨"main", [3], 0, some (.call a)⟩ act) := by straight_row

theorem main_4 (act : ActId) : Goes "main" ⟨"main", [4], 0, none⟩
    (Code.rowAt code ⟨"main", [4], 0, none⟩ act) := by source_row
theorem main_5 (act : ActId) : Goes "main" ⟨"main", [5], 0, none⟩
    (Code.rowAt code ⟨"main", [5], 0, none⟩ act) := by source_row
theorem main_5_0_0 (act : ActId) : Goes "main" ⟨"main", [5, 0, 0], 0, none⟩
    (Code.rowAt code ⟨"main", [5, 0, 0], 0, none⟩ act) := by straight_row
theorem main_5_0_0_4 (act : ActId) : Goes "main" ⟨"main", [5, 0, 0], 4, none⟩
    (Code.rowAt code ⟨"main", [5, 0, 0], 4, none⟩ act) := by source_row
theorem main_6 (act : ActId) : Goes "main" ⟨"main", [6], 0, none⟩
    (Code.rowAt code ⟨"main", [6], 0, none⟩ act) := by straight_row
theorem main_6_4 (act : ActId) : Goes "main" ⟨"main", [6], 4, none⟩
    (Code.rowAt code ⟨"main", [6], 4, none⟩ act) := by source_row
theorem store_0 (act : ActId) : Goes "store" ⟨"store", [0], 0, none⟩
    (Code.rowAt code ⟨"store", [0], 0, none⟩ act) := by reference_row
theorem store_1 (act : ActId) : Goes "store" ⟨"store", [1], 0, none⟩
    (Code.rowAt code ⟨"store", [1], 0, none⟩ act) := by straight_row
theorem store_1_4 (act : ActId) : Goes "store" ⟨"store", [1], 4, none⟩
    (Code.rowAt code ⟨"store", [1], 4, none⟩ act) := by source_row

/-- A member's end returns nothing. -/
theorem end_2 (a act : ActId) : Code.rowAt code ⟨"main", [2], discardPhase, some (.call a)⟩ act = .finish (.ret []) := by
  kernel_rfl
theorem end_3 (a act : ActId) : Code.rowAt code ⟨"main", [3], discardPhase, some (.call a)⟩ act = .finish (.ret []) := by
  kernel_rfl

/-! ## The layout meets `MembersRealized` -/

/-- A point of the layout with the activation that launched its member. -/
def launchedBy (a : ActId) (pt : SourcePt) : SourcePt :=
  match pt.callAct? with
  | some _ => { pt with caller := some (.call a) }
  | none => pt

theorem launchedBy_key (pt : SourcePt) : ∃ a, launchedBy a (key pt) = pt := by
  obtain ⟨fn, pos, phase, caller⟩ := pt
  cases caller with
  | none => exact ⟨([], 0), rfl⟩
  | some role =>
    cases role with
    | call a => exact ⟨a, rfl⟩
    | member _ => exact ⟨([], 0), rfl⟩
    | launch _ _ _ => exact ⟨([], 0), rfl⟩

theorem each : ∀ e ∈ layout, ∀ a act, Goes e.2.1 (launchedBy a e.1) (Code.rowAt code (launchedBy a e.1) act) := by
  intro e mem a act
  simp only [layout, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact main_0 act
  · exact main_1 act
  · exact main_2 act
  · exact member_2 a act
  · exact member_3 a act
  · exact main_4 act
  · exact main_5 act
  · exact main_5_0_0 act
  · exact main_5_0_0_4 act
  · exact main_6 act
  · exact main_6_4 act
  · exact store_0 act
  · exact store_1 act
  · exact store_1_4 act

theorem isMember_shape {pt : SourcePt} {phase : Nat} (h : isMember pt phase = true) :
    ∃ a, pt = ⟨"main", [2], phase, some (.call a)⟩ ∨ pt = ⟨"main", [3], phase, some (.call a)⟩ := by
  obtain ⟨fn, pos, at_, caller⟩ := pt
  obtain ⟨h, called⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, stage⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨name, place⟩ := Bool.and_eq_true_iff.mp h
  obtain rfl : fn = "main" := eq_of_beq name
  obtain rfl : at_ = phase := eq_of_beq stage
  cases caller with
  | none => exact nomatch (show false = true from called)
  | some role =>
    cases role with
    | call a =>
      rcases Bool.or_eq_true_iff.mp place with two | three
      · obtain rfl : pos = [2] := eq_of_beq two
        exact ⟨a, .inl rfl⟩
      · obtain rfl : pos = [3] := eq_of_beq three
        exact ⟨a, .inr rfl⟩
    | member _ => exact nomatch (show false = true from called)
    | launch _ _ _ => exact nomatch (show false = true from called)

/-- A point one of the layout's classes marks is a member's, of `main`. -/
theorem marked {pt : SourcePt} {phase : Nat} {fn : String}
    (h : (if isMember pt phase then some "main" else none) = some fn) : isMember pt phase = true ∧ fn = "main" := by
  cases at_ : isMember pt phase with
  | true =>
    rw [at_] at h
    exact ⟨rfl, (Option.some.inj (show some "main" = some fn from h)).symm⟩
  | false =>
    rw [at_] at h
    exact nomatch (show (none : Option String) = some fn from h)

/-- The members of the case stay at their own points and end where the layout
says, for every view of its functions. -/
theorem membersRealized {K : Type} (prog : Prog String K) : MembersRealized code prog real := by
  refine ⟨fun pt fn ends => ?_, fun pt fn inside => ?_, fun fn e entry => ?_, fun pt act fn i _ _ site _ _ => ?_⟩
  · obtain ⟨a, rfl | rfl⟩ := isMember_shape (marked ends).1
    · exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, fun act => MemberEndRow.empty (end_2 a act)⟩
    · exact ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, fun act => MemberEndRow.empty (end_3 a act)⟩
  · obtain ⟨at_, rfl⟩ := marked inside
    obtain ⟨a, rfl | rfl⟩ := isMember_shape at_
    · exact ⟨3, by kernel_rfl⟩
    · exact ⟨4, by kernel_rfl⟩
  · have entry : (if fn = "main" then some { fn := "main", pos := [0] }
        else if fn = "store" then some { fn := "store", pos := [0] } else none) = some e := entry
    split at entry
    · cases entry
      exact ⟨by kernel_rfl, by kernel_rfl⟩
    · split at entry
      · cases entry
        exact ⟨by kernel_rfl, by kernel_rfl⟩
      · cases entry
  · obtain ⟨x, found, same⟩ := Option.map_eq_some_iff.mp (show (layout.find? (·.1 == key pt)).map (·.2) = some (fn, i) from site)
    have mem := List.mem_of_find?_eq_some found
    have at_ : x.1 = key pt := eq_of_beq (List.find?_some (p := fun (e : SourcePt × String × Nat) => e.1 == key pt) found)
    obtain ⟨a, back⟩ := launchedBy_key pt
    have row := each x mem a act
    rw [at_, back, show x.2.1 = fn from congrArg Prod.fst same] at row
    exact RowEnds.weaken (fun _ => goesOn_sound) row

end Probe.ParallelCaseRealizes.Views
