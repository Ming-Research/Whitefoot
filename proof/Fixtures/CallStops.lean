import Fixtures.MemberEnds

/-!
# Two stops `NodeRealized` admits and `CallStepsProgress` denies

Each code realizes its nodes as `NodeRealized` asks and stops for
`whyNoArm`, a reason `L6Stuck` names: at an atomic statement whose guard's
test is not defined for that reason, and at a match whose row reads a place
after its selection and then is not defined for that reason, though the match
has an else arm. Each `example` proves the clause of the node at which the run
stops.
-/

namespace Probe.CallStops

open Kernel Probe Probe.Calls Probe.Dedup

/-- Whether a run stopped with the root strand stuck for `why`. -/
def stopsFor (why : String) (o : Outcome Pt) : Bool :=
  match o with
  | .stopped [([], .stuck w)] _ => w == why
  | _ => false

example : L6Stuck whyNoArm := by unfold L6Stuck; decide

/-- An atomic statement whose guard's test is `test`. -/
def guarded (test : Test) : Rows := Rows.ofFns [[
  fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 1)),
  fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o { test := fun _ => test } (0, 2))),
  fun _ => .finish (.atomicEnd (0, 3)),
  fun _ => .finish (.ret [statusOwned 0]) ]]

#guard stopsFor whyNoArm (run (guarded (.outside whyNoArm)))
#guard exitOf (run (guarded (.result true))) == some 0

example (prog : Prog FTy Clause) (r : Realization FTy Pt) (f : Fn FTy Clause) (b : BodyView FTy)
    (i : Nat) (act : ActId) (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink) (hn : b.node i = .other) :
    NodeRealized (guarded (.outside whyNoArm)) prog r f b (0, 1) act i := by
  refine node_other hi hr hn ?_
  refine RowEnds.read _ _ fun h => ?_
  have hout : ¬ L6Stuck "not a handle" := by unfold L6Stuck; decide
  unfold handleOf
  split
  · exact RowEnds.finish _ trivial
  · exact RowEnds.outside _ hout

/-- A match whose selection is `sel` of its scrutinee's place. -/
def matched (sel : Place → Held → Row Pt) : Rows := Rows.ofFns [[
  fun a => .write (v a "x") (.owned (u8 0)) (.finish (.goto (0, 1))),
  fun a => .read (v a "x") (sel (v a "x")),
  fun _ => .finish (.ret [statusOwned 0]) ]]

/-- A selection that reads the scrutinee again before it finds no arm. -/
def lateNoArm (p : Place) : Held → Row Pt := fun _ => .read p fun _ => .outside whyNoArm

#guard stopsFor whyNoArm (run (matched lateNoArm))
#guard exitOf (run (matched fun _ _ => .finish (.goto (0, 2)))) == some 0

example (prog : Prog FTy Clause) (r : Realization FTy Pt) (f : Fn FTy Clause) (b : BodyView FTy)
    (i : Nat) (act : ActId) (hi : i ≠ b.normalExit) (hr : i ≠ b.returnSink)
    (hn : b.node i = .matchOn .u8 [] true) :
    NodeRealized (matched lateNoArm) prog r f b (0, 1) act i := by
  have hx : ∃ (ev : (Held → Row Pt) → Row Pt) (sel : Held → Row Pt),
      Code.rowAt (matched lateNoArm) (0, 1) act = ev sel ∧ Evaluates (fun _ => True) ev ∧
      (∀ w : Owned, sel (.owned w) = .outside whyNoArm →
        armSelects (r.variantOf .u8 w) w.intValue [] true = false) ∧
      ∀ h, RowEnds ownedByNoKind (fun why => why = whyNoArm ∨ ¬ L6Stuck why) (sel h) :=
    ⟨fun k => .read (v act "x") k, lateNoArm (v act "x"), rfl,
      fun _ => ReachesWith.read _ _ fun h => ReachesWith.here h trivial,
      fun _ h => (by cases h), fun _ => RowEnds.read _ _ fun _ => RowEnds.outside _ (Or.inl rfl)⟩
  unfold NodeRealized
  simp only [ite_eq_right hi, ite_eq_right hr, hn]
  exact hx

end Probe.CallStops
