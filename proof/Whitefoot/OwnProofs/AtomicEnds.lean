module

public import Whitefoot.SourceRowsProof.Operands

/-!
# The rows that complete an atomic statement (#2011)

A source completes an atomic statement by a row of its own, at the end of the
statement's block or on a way out of it: the row reads and writes nothing
(`sourceRow_ends`), so it leaves the object's state as it finds it [SHARE-2].
-/

@[expose] public section


namespace Kernel
namespace AtomicEnds

open RowFinishes

variable {P : Type}

/-- The control completes no atomic statement. -/
def Stays : Control P → Prop
  | .atomicEnd _ => False
  | _ => True

set_option maxHeartbeats 4000000 in
/-- A statement's row at another phase completes no atomic statement. -/
theorem stmtRow_stays (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) (seven : pt.phase ≠ 7) (twelve : pt.phase ≠ 12) :
    RowFinishes Stays (stmtRow mk prm src info pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated, ObjectOp.apply]
  refine RowFinishes.of_ite (fun _ => ?_) (fun _ => ?_)
  all_goals repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | exact absurd (by assumption) seven
    | exact absurd (by assumption) twelve
    | exact RowFinishes.of_tailRow fun _ _ => True.intro
    | exact RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
    | exact RowFinishes.of_targetRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
        (fun _ _ _ _ => True.intro)
    | exact RowFinishes.of_targetUpdateRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
        (fun _ _ _ _ => True.intro)
    | exact RowFinishes.of_startTargetRow fun _ _ _ _ _ => True.intro
    | (apply RowFinishes.of_propagateCont <;> intro)
    | (apply RowFinishes.of_takeHeld; intro)
    | (apply RowFinishes.of_takeOne; intro)
    | apply RowFinishes.of_writeAll
    | apply RowFinishes.write
    | (apply RowFinishes.consume; intro)
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (apply RowFinishes.of_withPlace; intro)
    | (apply RowFinishes.of_withHandles; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | (apply RowFinishes.of_withExprs; intro)
    | dsimp only
    | split

/-- At the end of an atomic statement's block, and at a completion on a way out,
a statement's row does nothing else. -/
theorem stmtRow_ends (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) (at_ : pt.phase = 7 ∨ pt.phase = 12) :
    ∃ n, stmtRow mk prm src info pt act f pi = .finish (.atomicEnd n) := by
  rcases at_ with at_ | at_
  · have early : (leavePhase 0 ≤ 7) = False := eq_false (by decide)
    exact ⟨mk { pt with phase := 8 } [], by simp only [stmtRow, at_, early, ↓reduceIte] <;> rfl⟩
  · have early : (leavePhase 0 ≤ 12) = False := eq_false (by decide)
    exact ⟨mk { pt with phase := 13 } [], by simp only [stmtRow, at_, early, ↓reduceIte] <;> rfl⟩

theorem holdRow_stays (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (pt : SourcePt)
    (act : ActId) (pi : PosInfo) (m : PartMove) (second : Nat) :
    RowFinishes Stays (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ True.intro
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

theorem listRow_stays (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (pt : SourcePt)
    (act : ActId) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    RowFinishes Stays (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  simp only [callRow, ObjectOp.apply]
  repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | exact holdRow_stays mk prm src pt act pi _ _
    | exact RowFinishes.of_targetRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
        (fun _ _ _ _ => True.intro)
    | apply RowFinishes.write
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | dsimp only
    | split

/-- A source's row that can complete an atomic statement is at the end of the
statement's block or at a completion on a way out, and does nothing else. -/
theorem sourceRow_ends (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) :
    RowFinishes Stays (sourceRowWith mk prm src info pt act) ∨
      (pt.phase = 7 ∨ pt.phase = 12) ∧ ∃ n, sourceRowWith mk prm src info pt act = .finish (.atomicEnd n) := by
  have row : ∀ (q : SourcePt) (f : SourceFn) (pi : PosInfo), (q.phase = 7 ∨ q.phase = 12 → pt.phase = 7 ∨ pt.phase = 12) →
      sourceRowWith mk prm src info pt act = stmtRow mk prm src info q act f pi →
        RowFinishes Stays (sourceRowWith mk prm src info pt act) ∨
          (pt.phase = 7 ∨ pt.phase = 12) ∧ ∃ n, sourceRowWith mk prm src info pt act = .finish (.atomicEnd n) := by
    intro q f pi back same
    rw [same]
    by_cases at_ : q.phase = 7 ∨ q.phase = 12
    · exact .inr ⟨back at_, stmtRow_ends mk prm src info q act f pi at_⟩
    · exact .inl (stmtRow_stays mk prm src info q act f pi (fun h => at_ (.inl h)) (fun h => at_ (.inr h)))
  cases ordinary : pt.caller with
  | some =>
    left
    simp only [sourceRowWith, ordinary]
    exact .outside _
  | none =>
  cases hf : src.fn? pt.fn with
  | none =>
    left
    simp only [sourceRowWith, ordinary, hf]
    exact .outside _
  | some f =>
  cases hi : info f pt.pos with
  | none =>
    left
    simp only [sourceRowWith, ordinary, hf, hi]
    exact .outside _
  | some pi =>
  cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
  | some found =>
    obtain ⟨es, i, second⟩ := found
    left
    simp only [sourceRowWith, ordinary, hf, hi, stage]
    exact listRow_stays mk prm src pt act pi es i second
  | none =>
  cases moves : statementMove? prm src pt.fn pi.scope pi.stmt with
  | none => exact row pt f pi id (by simp only [sourceRowWith, ordinary, hf, hi, stage, moves])
  | some m =>
    by_cases start : pt.phase = 0
    · left
      simp only [sourceRowWith, ordinary, hf, hi, stage, moves, ite_eq_left start]
      exact holdRow_stays mk prm src pt act pi m _
    · refine row { pt with phase := if pt.phase = afterPartMove then 0 else pt.phase } f
        { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope } (fun at_ => ?_)
        (by simp only [sourceRowWith, ordinary, hf, hi, stage, moves, ite_eq_right start])
      dsimp only at at_
      split at at_
      · rcases at_ with at_ | at_ <;> cases at_
      · exact at_

/-- A row that ran to the completion of an atomic statement stood at the end of
the block or at a completion on a way out, and left the store as it was. -/
theorem completed {mk : SourcePt → List Passed → P} {prm : RowParams} {src : Source} {info : PosLookup}
    {pt : SourcePt} {act : ActId} {reach : StrandReach} {store store' : Store} {evs : List RowEvent} {n : P}
    (ran : execRow reach (sourceRowWith mk prm src info pt act) store [] = .ok store' evs (.atomicEnd n)) :
    (pt.phase = 7 ∨ pt.phase = 12) ∧ store' = store := by
  rcases sourceRow_ends mk prm src info pt act with stays | ⟨at_, q, row⟩
  · exact (own_execRow_finishes reach stays ran : Stays (.atomicEnd n)).elim
  · rw [row] at ran
    refine ⟨at_, ?_⟩
    unfold execRow at ran
    cases ran
    rfl

end AtomicEnds
end Kernel
