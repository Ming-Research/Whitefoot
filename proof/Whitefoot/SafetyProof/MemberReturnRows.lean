module

public import Whitefoot.OwnProofs.MemberRelation
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.SafetyProof.MemberTiming
public import Whitefoot.SafetyProof.ReturnPrefix

/-! # A pending return read on the stack of an in-order execution

Use the frame for the activation that reads the row. The machine
executes it with the original activation. A member handing back
control without a node executes an empty return instead. -/

@[expose] public section

namespace Kernel.DescribeProof

/-- Follow the actual predecessors, preserving the stack before
the row at the head is compared. -/
theorem stood_on_history {Ty : Type} [DecidableEq Ty]
    {A : Realized (Started SiteCode) SourcePt Ty} {m : Machine SourcePt}
    {xs : List (Machine SourcePt)}
    (entry : ∀ a, PointReading.act (Code.entry (P := SourcePt) A.code) a = a)
    (ex : Execution A.code A.env (m :: xs)) (limit : NoneTaken m)
    (rows : ∀ u ys, u :: ys <:+ xs →
      RowsRealize A.code A.env A.tc A.pr A.prog A.nodeOf A.val u) :
    InOrder.Stood A.nodeOf A.prog m ∧ InOrder.PlainJoins m := by
  induction xs generalizing m with
  | nil =>
    have eq : m = Machine.start A.code := ex
    rw [eq]
    exact ⟨InOrder.Stood.initial (R := A) entry, InOrder.PlainJoins.initial A.code⟩
  | cons u ys ih =>
    obtain ⟨⟨source, step⟩, prev⟩ := execution_tail ex
    have path := newest_reached prev
    have old := ih prev (limit.before path (.step _ _ _ _ step (.refl _)))
      (fun v zs sub => rows v zs (sub.trans (List.suffix_cons u ys)))
    have read := rows u ys (List.suffix_refl _)
    have checks := InOrder.rows_of_turns (R := A) (reached_bare path) old.1 (InOrder.turns_of_read read)
    exact ⟨InOrder.Stood.step (R := A) old.1 path step limit checks (InOrder.points_of_read read),
      InOrder.PlainJoins.step (R := A) old.2 path step limit checks⟩

#print axioms stood_on_history

variable {Ty : Type} [DecidableEq Ty] {A : Realized (Started SiteCode) SourcePt Ty}
  {clock : InOrder.Numbering} {ord : ActOrder}
  {goes : Machine (InOrder.Point SourcePt) → StepSource → Machine (InOrder.Point SourcePt) → Prop}
  {n v w : Machine SourcePt} {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt}
  {t : Store} {es : List RowEvent} {rs : List Owned}

/-- Inputs to the simulation at one actual boundary, before
expanding a launch or an empty return into several steps. -/
structure MemberBoundary (A : Realized (Started SiteCode) SourcePt Ty)
    (sizes : InOrder.Numbering.Extra) (u : Machine SourcePt) : Prop where
  path : StepPath (InOrder.Timed A.code A.env sizes) (Machine.start A.code) u
  limit : NoneTaken u
  stacks : InOrder.Stood A.nodeOf A.prog u
  rows : InOrder.RowsAt A u
  readings : InOrder.FrameReadings A u
  waits : ∀ x ∈ u.strands, InOrder.WaitsInFrame x

theorem member_boundaries {m : Machine SourcePt} {xs : List (Machine SourcePt)}
    (entry : ∀ a, PointReading.act (Code.entry (P := SourcePt) A.code) a = a)
    (ex : Execution A.code A.env (m :: xs)) (limit : NoneTaken m)
    (rows : ∀ u ys, u :: ys <:+ xs →
      RowsRealize A.code A.env A.tc A.pr A.prog A.nodeOf A.val u) :
    ∃ sizes, TimedHistory A.code A.env sizes (m :: xs) ∧
      ∀ u ys, u :: ys <:+ xs → MemberBoundary A sizes u := by
  obtain ⟨sizes, timed⟩ := TimedHistory.choose ex
  refine ⟨sizes, timed, ?_⟩
  intro u ys sub
  have part := sub.trans (List.suffix_cons m xs)
  have earlier := execution_suffix _ u ys ex part
  have none_ := limit.before (newest_reached earlier) (ObjectsMade.reaches_between xs m ex part)
  obtain ⟨stand, joins⟩ := stood_on_history (A := A) entry earlier none_
    (fun v zs before => rows v zs (before.trans ((List.suffix_cons u ys).trans sub)))
  have read := rows u ys sub
  exact ⟨(timed.suffix part).path, none_, stand,
    InOrder.rows_of_turns (R := A) (reached_bare (newest_reached earlier)) stand (InOrder.turns_of_read read),
    stand.readings (R := A) (InOrder.points_of_read read),
    fun x mem => stand.waits mem (joins x mem)⟩

#print axioms member_boundaries

local notation "Q" => InOrder.run A clock ord goes
local notation "view" => InOrder.project clock A.nodeOf n

/-- Neither the numbering nor the steps have to come from a run
covering other histories. Only the projected source is used. -/
theorem ReturnSeparation.of_projected
    (reach : (Q).ReachedWith (fun _ => True) view)
    (running : OrderedFrame A.code A.env n s st f)
    (rows : RowsRealize A.code A.env A.tc A.pr A.prog A.nodeOf A.val n)
    (stood : InOrder.Stood A.nodeOf A.prog n)
    (ran : A.result n st f = .ok t es (.ret rs))
    (tail : DecisionEndsAt A.run n f) :
    ReturnSeparation n v w s es := by
  obtain ⟨rest, frames⟩ := running.1.2.2.2.2.2
  rcases (rows s st f rest running.1 frames).2 with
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
