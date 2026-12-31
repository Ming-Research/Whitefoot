module

public import Whitefoot.SourceRowsProof
public import Whitefoot.MemberRowsProof

/-!
# A row that calls a function writes nothing

A statement's row evaluates the arguments of a call, reading and consuming, and
then leaves for the callee; what it writes, it writes in the row that takes the
result. So the records of a row that ends with a call are reads and
consumptions alone (`call_records`), and it puts no reference into a binding of
its activation [EXEC-2].
-/

@[expose] public section


namespace Kernel

variable {P P' : Type}

/-- The control leaves for a callee: one with a body, or the host. -/
def Control.Calls : Control P → Prop
  | .call .. | .host .. => True
  | _ => False

/-- Each way through the row that ends with a call makes no write before it. -/
inductive CallsUnwritten : Row P → Prop
  | outside (why : String) : CallsUnwritten (.outside why)
  | read (p : Place) (k : Held → Row P) : (∀ h, CallsUnwritten (k h)) → CallsUnwritten (.read p k)
  | consume (p : Place) {mark : Bool} (k : Held → Row P) :
      (∀ h, CallsUnwritten (k h)) → CallsUnwritten (.consume p k mark)
  | finish (c : Control P) : CallsUnwritten (.finish c)
  | apart {row : Row P} : RowFinishes (fun c => ¬ c.Calls) row → CallsUnwritten row

namespace CallsUnwritten

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)} {fuel : Nat}

private theorem rel : OperandRelation (fun (r _ : Row P) => CallsUnwritten r) where
  outside := fun why => .outside why
  read := fun p k _ h => .read p k h
  consume := fun p k _ _ h => .consume p k h

theorem of_ite {c : Prop} [Decidable c] {a b : Row P} (yes : c → CallsUnwritten a) (no : ¬ c → CallsUnwritten b) :
    CallsUnwritten (if c then a else b) := by
  split
  · exact yes ‹_›
  · exact no ‹_›

theorem of_withAtom {n : Tree} {k : Held → Row P} (hk : ∀ h, CallsUnwritten (k h)) :
    CallsUnwritten (withAtom prm src act scope fuel n k) :=
  (rel.operands prm src act scope fuel).1 n k k hk

theorem of_withPlace {n : Tree} {k : KeyedPlace → Row P} (hk : ∀ q, CallsUnwritten (k q)) :
    CallsUnwritten (withPlace prm src act scope fuel n k) :=
  (rel.operands prm src act scope fuel).2.1 n k k hk

theorem of_withAtoms {ns : List Tree} {k : List Held → Row P} (hk : ∀ hs, CallsUnwritten (k hs)) :
    CallsUnwritten (withAtoms prm src act scope fuel ns k) :=
  rel.atoms prm src act scope fuel ns k k hk

theorem of_withArgs {args : List (String × Tree)} {k : List (String × Held) → Row P}
    (hk : ∀ hs, CallsUnwritten (k hs)) : CallsUnwritten (withArgs prm src act scope fuel args k) :=
  rel.args prm src act scope fuel args k k hk

theorem of_enterTarget {mk : SourcePt → List Passed → P} {t : CallTarget} {hs : List Held} {dest : Place}
    {resume : Option P} : CallsUnwritten (enterTarget mk t hs dest resume) := by
  unfold enterTarget withPassed
  repeat' first
    | exact .outside _
    | exact .finish _
    | dsimp only
    | split

theorem of_targetRow {mk : SourcePt → List Passed → P} {t : CallTarget} {as : List Tree} {dest : Place}
    {resume : Option P} : CallsUnwritten (targetRow mk prm src act scope fuel t as dest resume) :=
  of_withAtoms fun _ => of_enterTarget

theorem of_targetUpdateRow {mk : SourcePt → List Passed → P} {u : TargetUpdate} {resume : Option P} :
    CallsUnwritten (targetUpdateRow mk prm src act scope fuel u resume) := by
  unfold targetUpdateRow takeUpdated
  refine of_withPlace fun q => ?_
  split
  · exact .consume _ _ fun _ => of_withAtoms fun _ => of_enterTarget
  · exact .read _ _ fun _ => of_withAtoms fun _ => of_enterTarget

end CallsUnwritten

set_option maxHeartbeats 4000000 in
private theorem stmtRow_unwritten (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) :
    CallsUnwritten (stmtRow mk prm src info pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated, ObjectOp.apply]
  refine CallsUnwritten.of_ite (fun _ => ?_) (fun _ => ?_)
  -- Follow the row to a call, or to a part that ends with none.
  repeat' first
    | exact .outside _
    | exact .finish _
    | exact .finish _ id
    | exact CallsUnwritten.of_targetRow
    | exact CallsUnwritten.of_targetUpdateRow
    | exact RowFinishes.of_tailRow fun _ _ => id
    | exact RowFinishes.of_edge (fun _ => id) fun _ _ _ _ => id
    | exact RowFinishes.of_startTargetRow fun _ _ _ _ _ => id
    | exact .apart (RowFinishes.of_tailRow fun _ _ => id)
    | exact .apart (RowFinishes.of_edge (fun _ => id) fun _ _ _ _ => id)
    | exact .apart (RowFinishes.of_startTargetRow fun _ _ _ _ _ => id)
    | (apply CallsUnwritten.of_withArgs; intro)
    | (apply CallsUnwritten.of_withPlace; intro)
    | (apply CallsUnwritten.of_withAtom; intro)
    | (apply CallsUnwritten.consume; intro)
    | (apply CallsUnwritten.read; intro)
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
    | (refine .apart ?_; apply RowFinishes.of_propagateCont <;> intro)
    | (refine .apart ?_; apply RowFinishes.of_takeHeld; intro)
    | (refine .apart ?_; apply RowFinishes.of_takeOne; intro)
    | (refine .apart ?_; apply RowFinishes.of_withHandles; intro)
    | (refine .apart ?_; apply RowFinishes.of_writeAll)
    | (refine .apart ?_; apply RowFinishes.write)
    | (refine .apart ?_; apply RowFinishes.of_withExpr; intro)
    | (refine .apart ?_; apply RowFinishes.of_withExprs; intro)
    | dsimp only
    | split

private theorem holdRow_unwritten (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (pi : PosInfo) (m : PartMove) (second : Nat) :
    RowFinishes (fun c => ¬ c.Calls) (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ id
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

private theorem listRow_unwritten (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    CallsUnwritten (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  simp only [callRow, ObjectOp.apply]
  repeat' first
    | exact .outside _
    | exact .finish _
    | exact .finish _ id
    | exact .apart (holdRow_unwritten mk prm src pt act pi _ _)
    | exact CallsUnwritten.of_targetRow
    | (apply CallsUnwritten.of_withArgs; intro)
    | (apply CallsUnwritten.of_withAtom; intro)
    | (apply CallsUnwritten.read; intro)
    | apply RowFinishes.write
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | (refine .apart ?_; apply RowFinishes.write)
    | (refine .apart ?_; apply RowFinishes.of_withExpr; intro)
    | dsimp only
    | split

theorem sourceRowWith_unwritten (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) : CallsUnwritten (sourceRowWith mk prm src info pt act) := by
  unfold sourceRowWith
  repeat' first
    | exact .outside _
    | exact stmtRow_unwritten _ _ _ _ _ _ _ _
    | exact .apart (holdRow_unwritten _ _ _ _ _ _ _ _)
    | exact listRow_unwritten _ _ _ _ _ _ _ _ _
    | dsimp only
    | split

private theorem plain_unwritten (c : SiteCode) (pt : SourcePt) (act : ActId) :
    CallsUnwritten (c.plainRow pt act) := by
  unfold SiteCode.plainRow
  repeat' first
    | exact sourceRowWith_unwritten _ _ _ _ _ _
    | exact .apart (loopHeaderRow_finishes (fun _ h => h) _ _ _)
    | exact .apart (loopEndRow_finishes (fun _ h => h) _ _ _)
    | exact .apart (edge_finishes (fun _ h => h) (fun _ _ _ _ h => h))
    | split

private theorem member_unwritten (w : MemberAt) (act : ActId) {row : Row SourcePt} (h : CallsUnwritten row) :
    CallsUnwritten (w.row act row) := by
  induction h with
  | outside why => exact .outside _
  | read p k _ ih => exact .read _ _ ih
  | consume p k _ ih => exact .consume _ _ ih
  | finish c =>
    cases c
    case tail => exact .outside _
    all_goals exact .finish _
  | apart ends =>
    exact .apart (w.row_finishes act (fun c hc => by cases c <;> exact hc) ends)

/-- So it is of every row of a source's code, a member's among them. -/
theorem SiteCode.rowAt_unwritten (c : SiteCode) (pt : SourcePt) (act : ActId) :
    CallsUnwritten (Code.rowAt c pt act) := by
  refine c.rowAt_cases pt act (K := CallsUnwritten) ?_ (sourceRowWith_unwritten _ _ _ _ _ _)
    (fun _ => plain_unwritten _ _ _) (.finish _) (fun w => .apart (w.handBack_finishes act fun h => h)) ?_
    (fun w _ _ => member_unwritten w act (plain_unwritten _ _ _))
  · intro s _
    unfold siteRow
    dsimp only
    repeat' first
      | exact .outside _
      | exact .finish _
      | exact .apart (readRefs_finishes _ (fun _ => .finish _ (fun h => h)) _ _)
      | split
  intro caller _ _ _
  unfold memberCallRow
  repeat' first
    | exact .outside _
    | exact .finish _
    | exact sourceRowWith_unwritten _ _ _ _ _ _
    | (unfold callRow; apply CallsUnwritten.of_withArgs; intro)
    | dsimp only
    | split

/-- A record of a read or a consumption. -/
def RowEvent.Takes : RowEvent → Prop
  | .access a _ => a.kind ≠ .write
  | .refBind .. => False

/-- A row that ends with a call records only reads and consumptions. -/
theorem CallsUnwritten.records {row : Row P} (h : CallsUnwritten row) {r : StrandReach} {ctl : Control P}
    (calls : ctl.Calls) {t : Store} {evs : List RowEvent} :
    ∀ {s : Store} {acc : List RowEvent}, (∀ e ∈ acc, e.Takes) → execRow r row s acc = .ok t evs ctl →
      ∀ e ∈ evs, e.Takes := by
  induction h with
  | outside why =>
    intro s acc _ run
    simp [execRow] at run
  | read p k _ ih =>
    intro s acc before run
    simp only [execRow] at run
    split at run
    · refine ih _ (fun e he => ?_) run
      rcases List.mem_append.1 he with he | he
      · exact before e he
      · obtain rfl := List.mem_singleton.1 he
        simp [RowEvent.Takes]
    · cases run
  | consume p k _ ih =>
    intro s acc before run
    simp only [execRow] at run
    split at run
    · refine ih _ (fun e he => ?_) run
      rcases List.mem_append.1 he with he | he
      · exact before e he
      · obtain rfl := List.mem_singleton.1 he
        simp [RowEvent.Takes]
    · cases run
  | finish c =>
    intro s acc before run
    simp only [execRow, RowResult.ok.injEq] at run
    rw [← run.2.1]
    exact before
  | apart no =>
    intro s acc _ run
    exact absurd calls (own_execRow_finishes r no run)

theorem SiteCode.call_records (c : SiteCode) {pt : SourcePt} {act : ActId} {r : StrandReach} {s t : Store}
    {evs : List RowEvent} {ctl : Control SourcePt} (calls : ctl.Calls)
    (run : execRow r (Code.rowAt c pt act) s [] = .ok t evs ctl) : ∀ e ∈ evs, e.Takes :=
  (c.rowAt_unwritten pt act).records calls (fun _ h => by cases h) run

end Kernel
