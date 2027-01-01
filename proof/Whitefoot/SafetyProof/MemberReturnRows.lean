module

public import Whitefoot.OwnProofs.MemberSource
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.SafetyProof.ReturnPrefix

/-! # A pending return read on the stack of an in-order execution

Use the frame for the activation that reads the row. The machine
executes it with the original activation. A member handing back
control without a node executes an empty return instead. -/

@[expose] public section

namespace Kernel.DescribeProof

variable {Ty : Type} [DecidableEq Ty] {A : Realized (Started SiteCode) SourcePt Ty}
  {clock : InOrder.Numbering} {ord : ActOrder}
  {goes : Machine (InOrder.Point SourcePt) → StepSource → Machine (InOrder.Point SourcePt) → Prop}
  {n v w : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
  {t : Store} {es : List RowEvent} {rs : List Owned}

local notation "Q" => InOrder.run A clock ord goes
local notation "view" => InOrder.project clock A.nodeOf n

/-- Neither the numbering nor the steps have to come from a run
covering other histories. Only the projected source is used. -/
theorem ReturnSeparation.of_projected
    (reach : (Q).ReachedWith (fun _ => True) view)
    (running : OrderedFrame A.code A.env n s st f)
    (rows : RowsRealizeAt A.code A.env A.tc A.pr A.prog A.nodeOf A.val n)
    (stood : InOrder.Stood A.nodeOf A.prog n)
    (ran : A.result n st f = .ok t es (.ret rs))
    (tail : DecisionEndsAt A.run n f) :
    ReturnSeparation n v w s es := by
  obtain ⟨rest, frames⟩ := running.1.2.2.2.2.2
  rcases RowsRealizeAt.turn rows running frames with
    ⟨fn, j, point, _⟩ | ⟨below, later, _, ends⟩
  case inr =>
    unfold Realized.result at ran
    rw [(MemberControl.handover ends).1, execRow] at ran
    cases ran
    exact ReturnSeparation.of_last (by simp)
  have stand := (stood st (List.mem_of_find?_eq_some running.1.2.2.1)).1
  rw [frames] at stand
  have top : InOrder.speaks A.nodeOf f rest := by
    have shape := stand
    cases shape with
    | own here => exact .inl here
    | member _ _ _ _ _ _ _ _ here _ =>
      rcases here with none_ | ends
      · exact stand.speaks A.code none_
      · cases point.symm.trans (InOrder.resume_node ends).2.1
  obtain ⟨g, gs, shape, orig, _, node, code⟩ := InOrder.speaking_head A.code top
  let mapped := InOrder.strand InOrder.Point.own (InOrder.stack A.nodeOf) clock.number st
  have run : (Q).Running view s mapped g := by
    refine ⟨⟨reach.2.2.1, InOrder.speaks_busy (R := A) top shape, InOrder.calm_project A ord goes clock n⟩,
      running.1.2.1, ?_, running.1.2.2.2.1, ?_, gs, ?_⟩
    · unfold InOrder.project
      rw [InOrder.lookup, running.1.2.2.1]
      rfl
    · change InOrder.mode InOrder.Point.own st.mode = .run
      rw [running.1.2.2.2.2.1]
      rfl
    · change InOrder.stack A.nodeOf st.frames = _
      rw [frames, shape]
  have res : (Q).result view mapped g = .ok t es (.ret rs) := by
    change execRow st.reach (Code.rowAt (InOrder.Program.mk A.code) g.point g.act) n.store [] = _
    rw [code, InOrder.exec]
    unfold Realized.result at ran
    rw [ran]
    rfl
  have still := InOrder.stack_still A.nodeOf (f :: rest) g (by rw [shape]; exact List.mem_cons_self)
  have values : (Q).val view g = A.val n f :=
    (InOrder.valuation_project clock A.nodeOf A.val n still).trans (congrArg (A.val n) orig)
  refine ReturnSeparation.of_running reach run res ?_
  intro fn' j' b d input atNode body found state h claim post first
  rw [values]
  exact tail fn' j' b d input (node.symm.trans atNode) body found state h claim post first

#print axioms ReturnSeparation.of_projected

end Kernel.DescribeProof
