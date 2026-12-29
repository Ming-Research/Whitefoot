import Whitefoot.SourceRowsProof
import Whitefoot.MemberRowsProof
import Whitefoot.ConcurrencyProof.StepHandles
import Whitefoot.OwnProofs.CutRow

namespace Kernel.MemberEntry

namespace ShareRead

private def Needs (has : ObjId → Prop) : Control SourcePt → Prop
  | .share o .. => has o
  | _ => True

/-- On a path to a share, operand evaluation may consume but cannot
install the handle. The selecting read supplies the exact object. -/
private inductive Before : Row SourcePt → Prop
  | apart {row} : RowFinishes (Needs fun _ => False) row → Before row
  | read (p : Place) (k : Held → Row SourcePt) : (∀ h, Before (k h)) → Before (.read p k)
  | consume (p : Place) (k : Held → Row SourcePt) {mark : Bool} :
      (∀ h, Before (k h)) → Before (.consume p k mark)
  | select (p : Place) (k : Held → Row SourcePt) :
      (∀ h, RowFinishes (Needs fun o => h = .owned (.handle o)) (k h)) → Before (.read p k)

private theorem related : OperandRelation (fun row (_ : Row SourcePt) => Before row) where
  outside := fun why => .apart (.outside why)
  read := fun p k _ h => .read p k h
  consume := fun p k _ _ h => .consume p k h

private theorem object (op : ObjectOp) (h : Held) (d : Place) (n : SourcePt) :
    Before (op.apply h d n) := by
  cases op <;> cases h <;> first
    | exact .apart (.outside _)
    | exact .apart (.finish _ trivial)
    | (refine .select _ _ ?_
       intro v
       cases v with
       | owned x => cases x <;> first | exact .outside _ | exact .finish _ rfl
       | _ => exact .outside _)

private theorem atom {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
    {fuel : Nat} {a : Tree} {op : ObjectOp} {d : Place} {n : SourcePt} :
    Before (withAtom prm src act scope fuel a fun h => op.apply h d n) :=
  (related.operands prm src act scope fuel).1 a _ (fun h => op.apply h d n) (fun h => object op h d n)

private abbrev Quiet := RowFinishes (Needs fun _ => False)

private theorem hold (mk : SourcePt → List Passed → SourcePt) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (pi : PosInfo) (m : PartMove) (second : Nat) :
    Quiet (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil => exact .finish _ trivial
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

-- Follow operand evaluation only on the object branches. The other
-- branches have no share control, regardless of what they write.
private theorem branches {c : Prop} [Decidable c] {a b : Row SourcePt}
    (yes : c → Before a) (no : ¬ c → Before b) : Before (if c then a else b) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

local macro "share_cases" : tactic => `(tactic|
  repeat' first
    | exact atom
    | (apply Before.read; intro)
    | (apply Before.consume; intro)
    | exact Before.apart (hold _ _ _ _ _ _ _ _)
    | (refine Before.apart ?_; exact .outside _)
    | (refine Before.apart ?_; exact .finish _ trivial)
    | (refine Before.apart ?_; apply RowFinishes.of_targetRow <;> intros <;> trivial)
    | (refine Before.apart ?_; apply RowFinishes.of_targetUpdateRow <;> intros <;> trivial)
    | (refine Before.apart ?_; apply RowFinishes.of_tailRow <;> intros <;> trivial)
    | (refine Before.apart ?_; apply RowFinishes.of_edge <;> intros <;> trivial)
    | (refine Before.apart ?_; apply RowFinishes.of_startTargetRow <;> intros <;> trivial)
    | (refine Before.apart ?_; apply RowFinishes.of_withArgs; intro)
    | (refine Before.apart ?_; apply RowFinishes.of_withPlace; intro)
    | (refine Before.apart ?_; apply RowFinishes.of_withAtom; intro)
    | (refine Before.apart ?_; apply RowFinishes.of_withHandles; intro)
    | (refine Before.apart ?_; apply RowFinishes.of_withExpr; intro)
    | (refine Before.apart ?_; apply RowFinishes.of_withExprs; intro)
    | (refine Before.apart ?_; apply RowFinishes.of_takeOne; intro)
    | (refine Before.apart ?_; apply RowFinishes.of_takeHeld; intro)
    | (refine Before.apart ?_; apply RowFinishes.of_propagateCont <;> intro)
    | (refine Before.apart ?_; apply RowFinishes.of_writeAll)
    | (refine Before.apart ?_; apply RowFinishes.write)
    | exact RowFinishes.outside _
    | exact RowFinishes.finish _ trivial
    | (apply RowFinishes.of_tailRow <;> intros <;> trivial)
    | (apply RowFinishes.of_edge <;> intros <;> trivial)
    | (apply RowFinishes.of_startTargetRow <;> intros <;> trivial)
    | (apply RowFinishes.of_propagateCont <;> intro)
    | (apply RowFinishes.of_takeHeld; intro)
    | (apply RowFinishes.of_takeOne; intro)
    | apply RowFinishes.of_writeAll
    | apply RowFinishes.write
    | (apply RowFinishes.consume; intro)
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (apply RowFinishes.of_withPlace; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | (apply RowFinishes.of_withExprs; intro)
    | dsimp only
    | split)

set_option maxHeartbeats 5000000 in
private theorem statement (mk : SourcePt → List Passed → SourcePt) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) :
    Before (stmtRow mk prm src info pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated]
  refine branches (fun _ => ?_) (fun _ => ?_)
  share_cases

private theorem listed (mk : SourcePt → List Passed → SourcePt) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    Before (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  simp only [callRow]
  share_cases

private theorem source (mk : SourcePt → List Passed → SourcePt) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) : Before (sourceRowWith mk prm src info pt act) := by
  unfold sourceRowWith
  repeat' first
    | exact .apart (.outside _)
    | exact statement _ _ _ _ _ _ _ _
    | exact .apart (hold _ _ _ _ _ _ _ _)
    | exact listed _ _ _ _ _ _ _ _ _
    | dsimp only
    | split

private theorem plain (c : SiteCode) (pt : SourcePt) (act : ActId) :
    Before (c.plainRow pt act) := by
  unfold SiteCode.plainRow
  repeat' first
    | exact source _ _ _ _ _ _
    | exact .apart (loopHeaderRow_finishes (fun _ => trivial) _ _ _)
    | exact .apart (loopEndRow_finishes (fun _ => trivial) _ _ _)
    | exact .apart (edge_finishes (fun _ => trivial) (fun _ _ _ _ => trivial))
    | split

private theorem member (w : MemberAt) (act : ActId) {row : Row SourcePt} (h : Before row) :
    Before (w.row act row) := by
  induction h with
  | read p k _ ih => exact .read _ _ ih
  | consume p k _ ih => exact .consume _ _ ih
  | apart ends => exact .apart (w.row_finishes act (fun c hc => by cases c <;> exact hc) ends)
  | select p k ends =>
    exact .select _ _ fun h => w.row_finishes act (fun c hc => by cases c <;> exact hc) (ends h)

private theorem atPoint (c : SiteCode) (pt : SourcePt) (act : ActId) :
    Before (Code.rowAt c pt act) := by
  refine c.rowAt_cases pt act (K := Before) ?_ (source _ _ _ _ _ _)
    (fun _ => plain _ _ _) (.apart (.finish _ trivial))
    (fun w => .apart (w.handBack_finishes act trivial)) ?_
    (fun w _ _ => member w act (plain _ _ _))
  · intro s _
    unfold siteRow
    dsimp only
    repeat' first
      | exact .apart (.outside _)
      | exact .apart (.finish _ trivial)
      | exact .apart (readRefs_finishes _ (fun _ => .finish _ trivial) _ _)
      | split
  intro caller _ _ _
  exact .apart (memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => trivial)

private theorem stored {row : Row SourcePt} (shape : Before row) {r : StrandReach}
    {o : ObjId} {dest : Place} {next : SourcePt} {s t : Store} {acc events : List RowEvent}
    (ran : execRow r row s acc = .ok t events (.share o dest next)) :
    ∃ p, HandleLeaves.Leaf s o p := by
  induction shape generalizing s acc with
  | apart quiet => exact False.elim (own_execRow_finishes r quiet ran)
  | read p k _ ih =>
    simp only [execRow] at ran
    split at ran
    · exact ih _ ran
    · cases ran
  | consume p k _ ih =>
    simp only [execRow] at ran
    split at ran
    · rename_i h u _ _ put
      obtain ⟨q, leaf⟩ := ih _ ran
      exact ⟨q, StepHandles.put_none_leaf put leaf⟩
    · cases ran
  | select p k ends =>
    simp only [execRow] at ran
    split at ran
    · rename_i h _ got
      have value : h = .owned (.handle o) := own_execRow_finishes r (ends h) ran
      exact ⟨p.redirectBy r.redirect, got.trans (congrArg some value)⟩
    · cases ran

end ShareRead

theorem shareSource {code : Started SiteCode} {r : StrandReach} {pt : SourcePt} {act : ActId}
    {s t : Store} {events : List RowEvent} {o : ObjId} {dest : Place} {next : SourcePt}
    (path : RowPrefix r (Code.rowAt code pt act) s (.finish (.share o dest next)) t events) :
    ∃ place, s.get? place = some (.owned (.handle o)) := by
  have ran : execRow r (Code.rowAt code.code pt act) s [] = .ok t events (.share o dest next) :=
    (CutRow.path_runs path).trans (by rw [execRow])
  exact ShareRead.stored (ShareRead.atPoint code.code pt act) ran

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.shareSource
