import Whitefoot.FirstCaseBodies
import Fixtures.RowsRealized

/-!
# The first case's generated code realizes its calls

`firstCaseCode`, the code the construct table generates for
`tests/programs/bound_context_block_end.wf`, realizes chapter 9's view of the
program under every environment (`firstCase_realizesCalls`): the starting call
of `wait_until_set` enters it with one argument and hands its result to
`pending`'s binding, each return keeps its value, ends the scope with its
releases and returns the value it reads back, and no other node calls, starts
or returns. It is the same code whose steps realize chapter 7's bodies
(`firstCase_realizes`, `Whitefoot/FirstCaseRealizes.lean`), and the layout
places every point those bodies give a node.

The rows are read over the source as a term (`firstSrc`), which the kernel
compares with the source `firstCaseCode` runs, so that a proof reduces a row
without reading the derivation tree again.
-/

namespace Probe.FirstCaseCalls

open Kernel
open Kernel.FirstCaseBody (cell handle pending waitResult)
open Probe.Dedup (siteIn siteIn_mem EachSite eachSite_mem site_at node_source node_ret node_other resultsTo_nil)
open Probe.RowsRealized (sourceExpr retList returnsHeld_list eq_single bindings_apart)

/-! ## The source as a term -/

open Lean Elab Term in
/-- The source of the first case, as a term. -/
elab "first_source%" : term => return sourceExpr firstCaseSource

def firstSrc : Source := first_source%

open Lean Meta Elab Tactic in
/-- Close an equation by reflexivity, leaving the comparison to the kernel. -/
elab "kernel_rfl" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← whnfR (← instantiateMVars (← g.getType))
  let some (_, lhs, _) := t.eq? | throwError "kernel_rfl: the goal is no equation"
  g.assign (← mkEqRefl lhs)

theorem firstSrc_eq : firstCaseSource = firstSrc := by kernel_rfl

theorem row_eq (pt : SourcePt) (act : ActId) :
    Code.rowAt firstCaseCode pt act = sourceRowOf firstCaseParams firstSrc posInfo pt act :=
  congrArg (fun s => sourceRowOf firstCaseParams s posInfo pt act) firstSrc_eq

/-- Prove a goal about a row of the first case: read it over the term, take
each of its steps and close what is left. -/
macro "first_row" : tactic =>
  `(tactic| (rw [row_eq]; unfold sourceRowOf sourceRowWith; row_auto))

/-! ## Chapter 9's view of the program -/

/-- The starting call of `wait_until_set`, whose argument moves `handle`. -/
def startSite : CallSite :=
  { callee := "wait_until_set", args := [.byValue true (some ⟨.binding handle, []⟩) [] "handle"], starts := true }

/-- `main`: 0 creates the cell; 1 to 4 are the counted loop's preheader,
header, update and exit; 5 shares the handle, 6 starts the call, 7 joins it
and 8 ends the loop body's scopes; 9 to 12 are the atomic statement; 13 is the
return, 14 the return sink and 15 the normal exit. -/
def bodyMain : BodyView String where
  nodes := [.other, .other, .other, .other, .other, .other, .call startSite 1, .other, .other, .other, .other,
    .other, .other, .ret [(.owned, "std::process::ExitStatus")]]
  statements := [0, 1, 5, 6, 9, 12, 13]
  entry := 0
  normalExit := 15
  returnSink := 14
  vertices := 16
  succ i := ([[1], [2], [5, 4], [2], [13], [6], [9], [8], [3], [12], [11], [7], [10], [14]] : List (List Nat)).getD i []
  contributes _ := []

/-- `wait_until_set`: 0 to 3 are its atomic statement, 4 is its return, 5 the
return sink and 6 the normal exit. -/
def bodyWait : BodyView String where
  nodes := [.other, .other, .other, .other, .ret [(.owned, "unit")]]
  statements := [0, 1, 4]
  entry := 0
  normalExit := 6
  returnSink := 5
  vertices := 7
  succ i := ([[1], [2], [3], [4], [5]] : List (List Nat)).getD i []
  contributes _ := []

def fnMain : Fn String Unit where
  name := "main"
  boundary := ⟨[], ["std::process::ExitStatus"], [], true, [], [], false, false⟩
  body := some bodyMain

def fnWait : Fn String Unit where
  name := "wait_until_set"
  boundary := ⟨[⟨"cell", .owned, "Shared<u64>"⟩], ["unit"], [], true, [], [], false, false⟩
  body := some bodyWait

def prog : Prog String Unit := [fnMain, fnWait]

def atMain (pos : SPos) (phase : Nat) : SourcePt := ⟨"main", pos, phase, none⟩
def atWait (pos : SPos) (phase : Nat) : SourcePt := ⟨"wait_until_set", pos, phase, none⟩

/-- Each point of the code at its node, the return's second step at the
return sink and the position after a body's last statement at its normal
exit. -/
def layout : List (SourcePt × String × Nat) :=
  [(atMain [0] 0, "main", 0), (atMain [1] 0, "main", 1), (atMain [1] 2, "main", 2), (atMain [1] 3, "main", 3),
   (atMain [1] (leavePhase 1), "main", 4), (atMain [1, 0, 0] 0, "main", 5), (atMain [1, 0, 1] 0, "main", 6),
   (atMain [1, 0, 1] 5, "main", 7), (atMain [1, 0, 1] 6, "main", 8), (atMain [1, 0, 2] 0, "main", 9),
   (atMain [1, 0, 2] 7, "main", 10), (atMain [1, 0, 2] 8, "main", 11), (atMain [1, 0, 2, 0, 0] 0, "main", 12),
   (atMain [2] 0, "main", 13), (atMain [2] 4, "main", 14), (atMain [3] 0, "main", 15),
   (atWait [0] 0, "wait_until_set", 0), (atWait [0, 0, 0] 0, "wait_until_set", 1),
   (atWait [0] 7, "wait_until_set", 2), (atWait [0] 8, "wait_until_set", 3), (atWait [1] 0, "wait_until_set", 4),
   (atWait [1] 4, "wait_until_set", 5), (atWait [2] 0, "wait_until_set", 6)]

/-- The realization: the layout, each function's first point, and the type
cells chapter 7 reads. No path of the program has a step. -/
def real : Realization String SourcePt where
  site := siteIn layout
  entry n :=
    if n = "main" then some (atMain [0] 0) else if n = "wait_until_set" then some (atWait [0] 0) else none
  states _ _ := { tc := firstCaseCells, pr := fun _ => false,
                  resolve := fun p => if p.steps.isEmpty then some (.path ⟨p.root, []⟩) else none,
                  opened := [(FirstCaseBody.value, "u64"), (FirstCaseBody.waitValue, "u64")] }
  val _ _ := firstCaseValues
  variantOf _ _ := none
  okTag := 0
  errTag := 1

-- Every point chapter 7's bodies give a node is at a node here.
#guard firstCaseNodes.all fun e => (real.site e.1).isSome

/-! ## The returns -/

/-- The release of a `Shared<u64>` binding, as a scope exit lists it. -/
def handleRelease (act : ActId) (x : String) : Place × (Owned → List ObjId) :=
  (Place.binding act x, releaseWalk firstCaseCells "Shared<u64>")

/-- Keep a value, then end `x`'s scope with its release and go on. -/
def keepRow (act : ActId) (kept x : String) (sink : SourcePt) (h : Held) : Row SourcePt :=
  .write (Place.binding act kept) h (.finish (.scopeExit [x] [handleRelease act x] sink))

theorem main_return (act : ActId) : Code.rowAt firstCaseCode (atMain [2] 0) act =
    keepRow act FirstCaseBody.status cell (atMain [2] 4) (.owned (exitStatusValue 0)) := by kernel_rfl

theorem main_sink (act : ActId) :
    Code.rowAt firstCaseCode (atMain [2] 4) act = .read (Place.binding act FirstCaseBody.status) retList := by kernel_rfl

theorem wait_return (act : ActId) : Code.rowAt firstCaseCode (atWait [1] 0) act =
    keepRow act waitResult "cell" (atWait [1] 4) (.owned .unit) := by kernel_rfl

theorem wait_sink (act : ActId) :
    Code.rowAt firstCaseCode (atWait [1] 4) act = .read (Place.binding act waitResult) retList := by kernel_rfl

/-- A return of one value that keeps it, ends one scope and goes to a sink
that reads it back, its type having copy. -/
theorem returns_kept {f : Fn String Unit} {b : BodyView String} {act : ActId} {kept x t : String} {sink : SourcePt}
    (hone : f.boundary.results = [t]) (hcopy : firstCaseCells.copy t = true) (hne : x ≠ kept)
    (hsite : real.site sink = some (f.name, b.returnSink))
    (hsink : Code.rowAt firstCaseCode sink act = .read (Place.binding act kept) retList) :
    ReturnsWith firstCaseCode real f b act fun rs => keepRow act kept x sink (rs.headD (.owned .unit)) := by
  intro rs hlen
  obtain ⟨h, rfl⟩ := eq_single _ (hlen.trans (congrArg List.length hone))
  refine Or.inr ⟨[Place.binding act kept], [x], [handleRelease act x], sink, ⟨_, rfl, rfl⟩, ?_, ?_,
    hsite, ?_⟩
  · intro y hy q hq
    simp only [List.mem_singleton] at hy hq
    subst hy hq
    exact bindings_apart hne
  · intro q hq ends
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hq ends
    subst hq
    injection (show Root.binding act kept = Root.binding act x from ends) with _ same
    exact hne same.symm
  · rw [hone]
    exact ⟨retList, Or.inr ⟨hcopy, hsink⟩, fun h => returnsHeld_list h⟩

/-- A return sink that reads the one held result, its type having copy. -/
theorem node_readSink {f : Fn String Unit} {b : BodyView String} {pt : SourcePt} {act : ActId} {i : Nat}
    {p : Place} {t : String} (hi : i ≠ b.normalExit) (hs : i = b.returnSink) (hone : f.boundary.results = [t])
    (hcopy : firstCaseCells.copy t = true) (hrow : Code.rowAt firstCaseCode pt act = .read p retList) :
    NodeRealized firstCaseCode prog real f b pt act i := by
  have hx : ∃ qs : List Place, qs.length = f.boundary.results.length ∧
      TakesToReturn (real.states f.name b.returnSink).tc.copy (qs.zip f.boundary.results) []
        (Code.rowAt firstCaseCode pt act) := by
    rw [hone]
    exact ⟨[p], rfl, retList, Or.inr ⟨hcopy, hrow⟩, fun h => returnsHeld_list h⟩
  unfold NodeRealized
  simp only [ite_eq_right hi, ite_eq_left hs]
  exact hx

theorem node_end {f : Fn String Unit} {b : BodyView String} {pt : SourcePt} {act : ActId} {i : Nat}
    (hi : i = b.normalExit) (h : Code.rowAt firstCaseCode pt act = .outside whyNormalExit) :
    NodeRealized firstCaseCode prog real f b pt act i := by
  unfold NodeRealized
  simp only [ite_eq_left hi]
  exact h

/-! ## Each point -/

/-- A point of `main` or `wait_until_set` that is at no call and no return. -/
abbrev Plain (f : Fn String Unit) (b : BodyView String) (pt : SourcePt) (i : Nat) : Prop :=
  ∀ act, NodeRealized firstCaseCode prog real f b pt act i

/-- The guard's comparison fails for no reason chapter 9's judgments exclude. -/
theorem compare_error {targs : List String} {vs : List Owned} {why : String}
    (h : firstCaseParams.operation "!=" targs vs = .error why) : ¬ L6Stuck why := by
  have h : tableOperation "!=" targs vs = .error why := h
  unfold tableOperation at h
  repeat' split at h
  all_goals first
    | contradiction
    | (cases h; unfold L6Stuck; decide)
    | (cases h; unfold L6Stuck; decide +kernel)

theorem main_0 : Plain fnMain bodyMain (atMain [0] 0) 0 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem main_1 : Plain fnMain bodyMain (atMain [1] 0) 1 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
/-- The header reads the binder and the bound and goes to the body or to the
loop's exit by their order. -/
theorem main_1_2 : Plain fnMain bodyMain (atMain [1] 2) 2 := fun _ =>
  node_other (by decide) (by decide) rfl (by
    rw [row_eq]
    unfold sourceRowOf sourceRowWith
    row_step
    row_step
    row_step <;> first
      | (rename_i lo hi
         by_cases below : lo < hi
         · rw [ite_eq_left below]; row_auto
         · rw [ite_eq_right below]; row_auto)
      | row_auto)
theorem main_1_3 : Plain fnMain bodyMain (atMain [1] 3) 3 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem main_1_leave : Plain fnMain bodyMain (atMain [1] (leavePhase 1)) 4 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem main_1_0_0 : Plain fnMain bodyMain (atMain [1, 0, 0] 0) 5 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem main_1_0_1_5 : Plain fnMain bodyMain (atMain [1, 0, 1] 5) 7 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem main_1_0_1_6 : Plain fnMain bodyMain (atMain [1, 0, 1] 6) 8 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem main_1_0_2 : Plain fnMain bodyMain (atMain [1, 0, 2] 0) 9 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem main_1_0_2_7 : Plain fnMain bodyMain (atMain [1, 0, 2] 7) 10 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem main_1_0_2_8 : Plain fnMain bodyMain (atMain [1, 0, 2] 8) 11 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem main_1_0_2_0_0 : Plain fnMain bodyMain (atMain [1, 0, 2, 0, 0] 0) 12 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
/-- The row that begins the statement, whose guard compares the state with
zero. -/
theorem wait_0 : Plain fnWait bodyWait (atWait [0] 0) 0 := fun _ =>
  node_other (by decide) (by decide) rfl (by
    rw [row_eq]
    unfold sourceRowOf sourceRowWith
    (repeat' row_step) <;> first
      | (refine fun _ => Probe.RowsRealized.rowTest_ends ?_
         (repeat' row_step) <;> first
          | exact compare_error ‹_›
          | row_close)
      | row_close)
theorem wait_0_0_0 : Plain fnWait bodyWait (atWait [0, 0, 0] 0) 1 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem wait_0_7 : Plain fnWait bodyWait (atWait [0] 7) 2 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)
theorem wait_0_8 : Plain fnWait bodyWait (atWait [0] 8) 3 := fun _ =>
  node_other (by decide) (by decide) rfl (by first_row)

theorem main_2 : Plain fnMain bodyMain (atMain [2] 0) 13 := fun act =>
  node_ret (by decide) (by decide) rfl (fun k => k [.owned (exitStatusValue 0)])
    (fun rs => keepRow act FirstCaseBody.status cell (atMain [2] 4) (rs.headD (.owned .unit))) (main_return act)
    (fun _ => ReachesWith.here _ rfl) (returns_kept rfl (by decide) (by decide) rfl (main_sink act))
theorem main_2_4 : Plain fnMain bodyMain (atMain [2] 4) 14 := fun act =>
  node_readSink (by decide) rfl rfl (by decide) (main_sink act)
theorem main_3 : Plain fnMain bodyMain (atMain [3] 0) 15 := fun _ => node_end rfl (by kernel_rfl)
theorem wait_1 : Plain fnWait bodyWait (atWait [1] 0) 4 := fun act =>
  node_ret (by decide) (by decide) rfl (fun k => k [.owned .unit])
    (fun rs => keepRow act waitResult "cell" (atWait [1] 4) (rs.headD (.owned .unit))) (wait_return act)
    (fun _ => ReachesWith.here _ rfl) (returns_kept rfl (by decide) (by decide) rfl (wait_sink act))
theorem wait_1_4 : Plain fnWait bodyWait (atWait [1] 4) 5 := fun act =>
  node_readSink (by decide) rfl rfl (by decide) (wait_sink act)
theorem wait_2 : Plain fnWait bodyWait (atWait [2] 0) 6 := fun _ => node_end rfl (by kernel_rfl)

/-- What the start's row ends with: a start at the callee's entry, with the
one argument for `cell` and its result to `pending`'s binding. -/
def Starts (act : ActId) (ctl : Control SourcePt) : Prop :=
  ∃ h next, ctl = .start (atWait [0] 0) [("cell", h)] (some (Place.binding act pending)) next none

theorem start_row (act : ActId) :
    RowEnds (Starts act) (fun why => ¬ L6Stuck why) (Code.rowAt firstCaseCode (atMain [1, 0, 1] 0) act) := by
  rw [row_eq]
  unfold sourceRowOf sourceRowWith
  (repeat' row_step) <;> first
    | exact ⟨_, _, rfl⟩
    | (unfold L6Stuck; decide)

theorem main_1_0_1 : Plain fnMain bodyMain (atMain [1, 0, 1] 0) 6 := fun act =>
  node_source (g := fnWait) (by decide) (by decide) rfl rfl rfl <|
    Probe.RowsRealized.rowEnds_mono (fun _ ⟨_, _, eq⟩ => ⟨_, _, rfl, Or.inr ⟨rfl, _, _, _, eq, fun _ => rfl, rfl⟩⟩) (fun _ h => h)
      (start_row act)

theorem nodesRealized : EachSite (fun pt fn i => ∀ (act : ActId) (f : Fn String Unit) (b : BodyView String),
    prog.fn? fn = some f → f.body = some b → NodeRealized firstCaseCode prog real f b pt act i) layout :=
  ⟨site_at rfl rfl main_0, site_at rfl rfl main_1, site_at rfl rfl main_1_2, site_at rfl rfl main_1_3,
    site_at rfl rfl main_1_leave, site_at rfl rfl main_1_0_0, site_at rfl rfl main_1_0_1,
    site_at rfl rfl main_1_0_1_5, site_at rfl rfl main_1_0_1_6, site_at rfl rfl main_1_0_2,
    site_at rfl rfl main_1_0_2_7, site_at rfl rfl main_1_0_2_8, site_at rfl rfl main_1_0_2_0_0,
    site_at rfl rfl main_2, site_at rfl rfl main_2_4, site_at rfl rfl main_3, site_at rfl rfl wait_0,
    site_at rfl rfl wait_0_0_0, site_at rfl rfl wait_0_7, site_at rfl rfl wait_0_8, site_at rfl rfl wait_1,
    site_at rfl rfl wait_1_4, site_at rfl rfl wait_2, trivial⟩

/-! ## The places the calls name -/

theorem rowEnds_all {ctl : Control SourcePt → Prop} (h : ∀ c, ctl c) :
    ∀ row : Row SourcePt, RowEnds ctl (fun _ => True) row
  | .read p k => .read p k fun x => rowEnds_all h (k x)
  | .consume p k _ => .consume p k fun x => rowEnds_all h (k x)
  | .write p v n => .write p v n (rowEnds_all h n)
  | .claim p u k => .claim p u k fun x => rowEnds_all h (k x)
  | .outside why => .outside why trivial
  | .finish c => .finish c (h c)

/-- A node that makes no call names no place. -/
theorem quiet {places : CodePath → List Place} {act : ActId} {node : NodeView String} {contrib : List PathAccess}
    (hn : node.callSite? = none) (ctl : Control SourcePt) :
    CallControlRealized prog places act node contrib ctl := by
  cases node <;> first
    | (cases ctl <;> exact True.intro)
    | cases hn

/-- The start hands its result to `pending`'s binding, and its argument is a
value, so no reference argument is to agree with a path. -/
theorem start_places {places : CodePath → List Place} {act : ActId} {ctl : Control SourcePt} (h : Starts act ctl) :
    CallControlRealized prog places act (.call startSite 1) [] ctl := by
  obtain ⟨_, _, rfl⟩ := h
  refine ⟨resultsTo_nil fun _ hd => ⟨pending, List.eq_of_mem_singleton hd⟩, Nat.le_refl 1, ?_⟩
  intro k paths _ hk _
  have hm : (CallArg.ref paths) ∈ startSite.args := List.mem_of_getElem? hk
  simp [startSite] at hm

theorem places_at (places : CodePath → List Place) (act : ActId) :
    ∀ x ∈ layout, ∀ (f : Fn String Unit) (b : BodyView String), prog.fn? x.2.1 = some f → f.body = some b →
      RowEnds (CallControlRealized prog places act (b.node x.2.2) (b.contributes x.2.2)) (fun _ => True)
        (Code.rowAt firstCaseCode x.1 act) := by
  have quietAt : ∀ x ∈ layout, x.2 ≠ ("main", 6) → ∀ (f : Fn String Unit) (b : BodyView String),
      prog.fn? x.2.1 = some f → f.body = some b → (b.node x.2.2).callSite? = none := by
    intro x hx hne f b hf hb
    simp only [layout, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
        | exact absurd rfl hne
        | (have ef : some fnMain = some f := hf
           cases ef
           have eb : some bodyMain = some b := hb
           cases eb
           rfl)
        | (have ef : some fnWait = some f := hf
           cases ef
           have eb : some bodyWait = some b := hb
           cases eb
           rfl)
  intro x hx f b hf hb
  by_cases hs : x.2 = ("main", 6)
  · have hp : x.1 = atMain [1, 0, 1] 0 := by
      revert hs
      simp only [layout, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [hs] at hf ⊢
    rw [hp]
    have ef : some fnMain = some f := hf
    cases ef
    have eb : some bodyMain = some b := hb
    cases eb
    exact Probe.RowsRealized.rowEnds_mono (fun _ h => start_places h) (fun _ _ => trivial) (start_row act)
  · exact rowEnds_all (quiet (quietAt x hx hs f b hf hb)) _

/-- No point of the first case is of a member of a parallel group. -/
theorem layout_plain : ∀ x ∈ layout, x.1.caller = none := by decide

/-- The code the construct table generates for the first case realizes the
program's calls, under every environment. No path of the program has a step,
so none has a position. -/
theorem firstCase_realizesCalls (env : Env) : RealizesCalls firstCaseCode env prog real := by
  refine ⟨?_, ?_, ?_⟩
  · intro pt act fn i f b hs hf hb
    exact eachSite_mem _ pt fn i layout nodesRealized (siteIn_mem layout pt (fn, i) hs) act f b hf hb
  · apply destinationsRealized_of
    intro pt act fn i f b hs hf hb places
    rw [(SourcePt.reading_plain (layout_plain (pt, fn, i) (siteIn_mem layout pt (fn, i) hs))).1]
    exact places_at places act (pt, fn, i) (siteIn_mem layout pt (fn, i) hs) f b hf hb
  · intro m s st fr fn i f b site store evs ctl args _ _ _ _ _ _ _ k move place offsets v bits signed z _ _ a q l t
      last res _
    exfalso
    have res : (if a.steps.isEmpty then some (Loc.path ⟨a.root, []⟩) else none) = some l := res
    cases e : a.steps with
    | nil =>
      rw [e] at last
      cases last
    | cons x xs => simp [e] at res

end Probe.FirstCaseCalls
