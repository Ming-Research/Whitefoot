module

public import Whitefoot.DescribeProof.InPlaceOpening
public import Whitefoot.DescribeProof.CallLanding
public import Whitefoot.DescribeProof.Forms.Returning.ListTargets

/-!
# The rows that end a function after an operation

A row returns only where its statement is a return or passes on a failed
outcome. The rest of the statement's row goes on, calls or leaves the
machine with no row.
-/

@[expose] public section


namespace Kernel.DescribeProof.InPlaceCalls

open FormsProof

section Row

variable {prm : RowParams} {src : Source} {act : ActId} {n : SourcePt}
  {scope : List (String × String)} {fuel : Nat}

/-- The control returns nothing. -/
def Remains (c : Control SourcePt) : Prop := ∀ rs, c ≠ .ret rs

theorem remains_edge {f : SourceFn} {pos : SPos} {ph : Nat} {est ends : List String} {target : Option Arrival}
    {first : List (Place × (Owned → List ObjId))} :
    RowFinishes Remains (edge (fun q _ => q) prm posInfo f act pos ph est target first ends) :=
  RowFinishes.of_edge (fun _ _ eq => nomatch eq) (fun _ _ _ _ _ eq => nomatch eq)

theorem remains_apply {op : ObjectOp} {v : Held} {dest : Place} : RowFinishes Remains (op.apply v dest n) :=
  ListStage.of_apply fun _ next _ rs eq => by
    rw [eq] at next
    cases next

set_option maxHeartbeats 8000000 in
/-- The first row of a statement that is no return and passes on no
outcome returns nothing. -/
theorem stmtRow_remains {f : SourceFn} {pi : PosInfo} {pt : SourcePt} (first : pt.phase = 0)
    (still : pi.stmt.prod ≠ "return_stmt") (passed : propagated? pi.stmt = none) :
    RowFinishes Remains (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  obtain ⟨name, pos, ph, own⟩ := pt
  dsimp only at first
  have none_ : ∀ {rhs e : Tree}, pi.stmt.kids.find? (·.prod == "propagate_let_rhs") = some rhs →
      rhs.kids.find? (·.prod == "expr") = some e → False := by
    intro rhs e right expr
    have is : propagated? pi.stmt = some e := by
      unfold propagated?
      rw [right]
      exact expr
    rw [passed] at is
    cases is
  have zero : ¬(ph == 0) = true → False := fun ne => ne (by rw [first]; rfl)
  simp only [stmtRow, routeReturn]
  refine RowFinishes.of_ite (fun _ => remains_edge) (fun _ => ?_)
  repeat' first
    | exact absurd first (by decide)
    | exact (zero (by assumption)).elim
    | exact (still (by assumption)).elim
    | exact (none_ (by assumption) (by assumption)).elim
    | with_reducible exact .outside _
    | with_reducible exact remains_edge
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible apply RowFinishes.of_withHandles; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_withExprs; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible show RowFinishes _ (callRow _ _ _ _ _ _ _ _ _ _)
       exact ListStage.of_callRow fun _ _ _ _ _ eq => nomatch eq)
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_targetRow (fun _ _ _ _ _ eq => nomatch eq) (fun _ _ _ _ _ _ _ eq => nomatch eq)
         (fun _ _ _ _ _ eq => nomatch eq))
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact RowFinishes.of_targetUpdateRow (fun _ _ _ _ _ eq => nomatch eq) (fun _ _ _ _ _ _ _ eq => nomatch eq)
         (fun _ _ _ _ _ eq => nomatch eq))
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_startTargetRow fun _ _ _ _ _ _ eq => nomatch eq)
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ _ eq => nomatch eq)
    | (with_reducible show RowFinishes _ (updateRow _ _ _ _ _ _ _ _)
       exact ListStage.of_updateRow fun _ _ _ _ _ _ eq => nomatch eq)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact remains_apply)
    | (with_reducible refine .finish _ ?_
       exact fun _ eq => nomatch eq)
    | dsimp only
    | split

/-- The call of a guard returns nothing from the row's own activation. -/
theorem guardRow_remains {caller : String} {p : SourcePt} {scope : List (String × String)} {fuel : Nat} {g : Tree} :
    RowFinishes Remains (CallPoints.guardRow prm src caller p act scope fuel g) := by
  unfold CallPoints.guardRow
  dsimp only
  split
  · exact ListStage.of_callRow fun _ _ _ _ _ eq => nomatch eq
  · exact RowFinishes.of_targetRow (fun _ _ _ _ _ eq => nomatch eq) (fun _ _ _ _ _ _ _ eq => nomatch eq)
      (fun _ _ _ _ _ eq => nomatch eq)
  · exact .outside _

private theorem refs_remain (home : String → ActId) {k : List (String × Held) → Row SourcePt}
    (rest : ∀ refs, RowFinishes Remains (k refs)) : ∀ names read, RowFinishes Remains (readRefs home names read k)
  | [], read => rest read
  | _ :: names, _ => .read _ _ fun _ => refs_remain home rest names _

theorem loopHeader_remains {f : SourceFn} {pt : SourcePt} : RowFinishes Remains (loopHeaderRow f pt act) := by
  unfold loopHeaderRow
  split
  · exact .outside _
  · refine .read _ _ fun i => .read _ _ fun u => ?_
    split
    · split
      · exact refs_remain _ (fun _ => .finish _ fun _ eq => nomatch eq) _ _
      · exact .finish _ fun _ eq => nomatch eq
    · exact .outside _

end Row

/-- A row that returns after an operation is a return's, or a propagation's
that failed. -/
theorem returning_kind {R : Reader} {src : SourceProgram} {fn : SourceFn}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {strand : Strand SourcePt} {s0 stmt : Tree} {st : State (R.setting src)} {inputs : SValuation → Prop}
    {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree}
    {store : Store} {events : List RowEvent} {rs : List Owned}
    (here : Here R src m prior s f strand fn s0 st inputs)
    (point : CallPoints.At R src f.point fn stmt rd fuel written)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events (.ret rs)) :
    stmt.prod = "return_stmt" ∨ ∃ rhs, propagated? stmt = some rhs := by
  refine Classical.byContradiction fun other => ?_
  by_cases guard : f.point.phase = guardCallPhase
  · obtain ⟨_, _, _, _, _, _, _, _, row⟩ := point.guard guard
    rcases here.shape with eq | ⟨zero, _⟩ | ⟨_, eq⟩
    · rw [eq, row] at ran
      exact own_execRow_finishes strand.reach guardRow_remains ran rs rfl
    · exact absurd (guard.symm.trans zero) (by decide)
    · rw [eq] at ran
      exact own_execRow_finishes strand.reach loopHeader_remains ran rs rfl
  obtain ⟨pi, rfl, _, _, row⟩ := point.row guard
  have source := (here.row ran (fun _ eq => nomatch eq)).resolve_right fun h => by
    have phases := point.phase.imp_right fun h => h.resolve_right guard
    unfold afterPartMove at phases
    omega
  rw [source, row] at ran
  refine own_execRow_finishes strand.reach (stmtRow_remains rfl (fun ret => other (.inl ret)) ?_) ran rs rfl
  cases passed : propagated? pi.stmt with
  | none => rfl
  | some rhs => exact (other (.inr ⟨rhs, passed⟩)).elim

end Kernel.DescribeProof.InPlaceCalls
