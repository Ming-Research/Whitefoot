import Fixtures.MemberEnds
import Whitefoot.CallProof.NodeEnds

/-!
# Two stops for `whyNoArm` that `NodeRealized` refuses

Each code stops for `whyNoArm`, a reason `L6Stuck` names: at an atomic
statement whose guard's test is not defined for that reason, and at a match
whose row reads a place after its selection and then is not defined for that
reason, though the match has an else arm. `NodeRealized` refuses each at the
node where the run stops, and admits beside each the code that runs to its
end.
-/

namespace Probe.CallStops

open Kernel Probe Probe.Calls Probe.Dedup

/-- Whether a run stopped with the root strand stuck for `why`. -/
def stopsFor (why : String) (o : Outcome Pt) : Bool :=
  match o with
  | .stopped [([], .stuck w)] _ => w == why
  | _ => false

/-- An atomic statement whose guard's test is `test`. -/
def guarded (test : Test) : Rows := Rows.ofFns [[
  fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 1)),
  fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o { test := fun _ => test } (0, 2))),
  fun _ => .finish (.atomicEnd (0, 3)),
  fun _ => .finish (.ret [statusOwned 0]) ]]

#guard stopsFor whyNoArm (run (guarded (.outside whyNoArm)))
#guard exitOf (run (guarded (.result true))) == some 0

theorem l6_noArm : L6Stuck whyNoArm := by unfold L6Stuck; decide

/-- What a row's end satisfies where the row is a read, for every value. -/
theorem read_ends {ctl : Control Pt → Prop} {out : String → Prop} {p : Place} {k : Held → Row Pt}
    (h : RowEnds ctl out (.read p k)) : ∀ x, RowEnds ctl out (k x) := by
  cases h
  assumption

theorem finish_ends {ctl : Control Pt → Prop} {out : String → Prop} {c : Control Pt}
    (h : RowEnds ctl out (.finish c)) : ctl c := by
  cases h
  assumption

theorem outside_ends {ctl : Control Pt → Prop} {out : String → Prop} {why : String}
    (h : RowEnds ctl out (.outside why)) : out why := by
  cases h
  assumption

/-- A guard whose test decides realizes a node of no kind of its own. -/
theorem guarded_node (test : Test) (ends : TestEnds (fun why => ¬ L6Stuck why) test) (prog : Prog FTy Clause)
    (r : Realization FTy Pt) (f : Fn FTy Clause) (b : BodyView FTy) (i : Nat) (act : ActId)
    (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .other) :
    NodeRealized (guarded test) prog r f b (0, 1) act i := by
  refine node_other hi hr hn ?_
  refine RowEnds.read _ _ fun h => ?_
  have hout : ¬ L6Stuck "not a handle" := by unfold L6Stuck; decide
  unfold handleOf
  split
  · exact RowEnds.finish _ fun _ => ends
  · exact RowEnds.outside _ hout

example (prog : Prog FTy Clause) (r : Realization FTy Pt) (f : Fn FTy Clause) (b : BodyView FTy)
    (i : Nat) (act : ActId) (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .other) :
    NodeRealized (guarded (.result true)) prog r f b (0, 1) act i :=
  guarded_node _ (.result true) prog r f b i act hi hr hn

/-- The guard not defined for `whyNoArm` realizes no node. -/
example (prog : Prog FTy Clause) (r : Realization FTy Pt) (f : Fn FTy Clause) (b : BodyView FTy)
    (i : Nat) (act : ActId) (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .other) :
    ¬ NodeRealized (guarded (.outside whyNoArm)) prog r f b (0, 1) act i := by
  intro h
  unfold NodeRealized at h
  simp only [ite_eq_right hi, ite_eq_right hr, hn] at h
  have row : RowEnds ownedByNoKind (fun why => ¬ L6Stuck why) (.finish (.atomicBegin (([], 0) : ObjId)
      { test := fun _ => .outside whyNoArm } ((0, 2) : Pt)) : Row Pt) := read_ends h (.owned (.handle ([], 0)))
  have test := finish_ends row []
  cases test
  exact absurd l6_noArm ‹_›

/-- A match whose selection is `sel` of its scrutinee's place. -/
def matched (sel : Place → Held → Row Pt) : Rows := Rows.ofFns [[
  fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1))),
  fun a => .read (v a "x") (sel (v a "x")),
  fun _ => .finish (.ret [statusOwned 0]) ]]

/-- A selection that reads the scrutinee again before it finds no arm. -/
def lateNoArm (p : Place) : Held → Row Pt := fun _ => .read p fun _ => .outside whyNoArm

#guard stopsFor whyNoArm (run (matched lateNoArm))
#guard exitOf (run (matched fun _ _ => .finish (.goto (0, 2)))) == some 0

/-- A match with an else arm whose row goes on in it. -/
example (prog : Prog FTy Clause) (r : Realization FTy Pt) (f : Fn FTy Clause) (b : BodyView FTy)
    (i : Nat) (act : ActId) (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink)
    (hn : b.node i = .matchOn .u8 [] true) :
    NodeRealized (matched fun _ _ => .finish (.goto (0, 2))) prog r f b (0, 1) act i := by
  have hx : ∃ (ev : (Held → Row Pt) → Row Pt) (sel : Held → Row Pt),
      Code.rowAt (matched fun _ _ => .finish (.goto (0, 2))) (0, 1) act = ev sel ∧ Evaluates (fun _ => True) ev ∧
      ∀ h, RowEnds ownedByNoKind (NoArmFor r .u8 [] true h) (sel h) :=
    ⟨fun k => .read (v act "x") k, fun _ => .finish (.goto (0, 2)), rfl,
      fun _ => ReachesWith.read _ _ fun h => ReachesWith.here h trivial, fun _ => RowEnds.finish _ trivial⟩
  unfold NodeRealized
  simp only [ite_eq_right hi, ite_eq_right hr, hn]
  exact hx

/-- The late selection realizes no match with an else arm, however its row is
taken apart into an evaluation and a selection: every value is one some arm
selects, so no way of the row may stop for `whyNoArm`. -/
example (prog : Prog FTy Clause) (r : Realization FTy Pt) (f : Fn FTy Clause) (b : BodyView FTy)
    (i : Nat) (act : ActId) (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink)
    (hn : b.node i = .matchOn .u8 [] true) :
    ¬ NodeRealized (matched lateNoArm) prog r f b (0, 1) act i := by
  intro h
  unfold NodeRealized at h
  simp only [ite_eq_right hi, ite_eq_right hr, hn] at h
  obtain ⟨ev, sel, row, evaluates, ends⟩ := h
  have all : RowEnds ownedByNoKind (fun why => ¬ L6Stuck why) (Code.rowAt (matched lateNoArm) (0, 1) act) := by
    rw [row]
    refine CallProof.reaches_ends (evaluates sel) (fun _ h => h) fun x _ => ?_
    refine CallProof.ends_mono (fun _ h => h) (fun why h => ?_) (ends x)
    rcases h with ⟨_, _, _, none_⟩ | h
    · simp [armSelects] at none_
    · exact h
  have all : RowEnds ownedByNoKind (fun why => ¬ L6Stuck why)
      (.read (v act "x") fun _ => .read (v act "x") fun _ => .outside whyNoArm : Row Pt) := all
  exact outside_ends (read_ends (read_ends all (.owned (u8 0))) (.owned (u8 0))) l6_noArm

end Probe.CallStops
