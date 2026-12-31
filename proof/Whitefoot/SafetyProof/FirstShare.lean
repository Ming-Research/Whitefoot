module

public import Whitefoot.SourceRowsProof
public import Whitefoot.MemberRowsProof
public import Whitefoot.ConcurrencyProof.StepHandles
public import Whitefoot.OwnProofs.CutRow

@[expose] public section


namespace Kernel.MemberEntry

def ObjectTarget (pt : SourcePt) (act : ActId) : Control SourcePt → Prop
  | .create _ _ _ dest _ | .share _ dest _ =>
    ∃ x, dest = Place.binding act x ∨ ∃ w : MemberAt,
      pt.caller = some (.member w) ∧ dest = Place.binding (w.home act x) x
  | _ => True

namespace ShareRead

def Needs (home : String → ActId) (has : ObjId → Prop) : Control SourcePt → Prop
  | .share o d _ => has o ∧ ∃ x, d = Place.binding (home x) x
  | .create _ _ _ d _ => ∃ x, d = Place.binding (home x) x
  | _ => True

/-- On a path to a share, operand evaluation may consume but cannot
install the handle. The selecting read supplies the exact object. -/
inductive Before (home : String → ActId) : Row SourcePt → Prop
  | apart {row} : RowFinishes (Needs home fun _ => False) row → Before home row
  | read (p : Place) (k : Held → Row SourcePt) : (∀ h, Before home (k h)) → Before home (.read p k)
  | consume (p : Place) (k : Held → Row SourcePt) {mark : Bool} :
      (∀ h, Before home (k h)) → Before home (.consume p k mark)
  | select (p : Place) (k : Held → Row SourcePt) :
      (∀ h, RowFinishes (Needs home fun o => h = .owned (.handle o)) (k h)) → Before home (.read p k)

private theorem related (home : String → ActId) : OperandRelation (fun row (_ : Row SourcePt) => Before home row) where
  outside := fun why => .apart (.outside why)
  read := fun p k _ h => .read p k h
  consume := fun p k _ _ h => .consume p k h

private theorem object (op : ObjectOp) (h : Held) (act : ActId) (x : String) (n : SourcePt) :
    Before (fun _ => act) (op.apply h (Place.binding act x) n) := by
  cases op <;> cases h <;> first
    | exact .apart (.outside _)
    | exact .apart (.finish _ ⟨x, rfl⟩)
    | (refine .select _ _ ?_
       intro v
       cases v with
       | owned val => cases val <;> first | exact .outside _ | exact .finish _ ⟨rfl, x, rfl⟩
       | _ => exact .outside _)

private theorem atom {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
    {fuel : Nat} {a : Tree} {op : ObjectOp} {x : String} {n : SourcePt} :
    Before (fun _ => act) (withAtom prm src act scope fuel a fun h => op.apply h (Place.binding act x) n) :=
  ((related fun _ => act).operands prm src act scope fuel).1 a _ (fun h => op.apply h (Place.binding act x) n) (fun h => object op h act x n)

abbrev Quiet (act : ActId) := RowFinishes (Needs (fun _ => act) fun _ => False)

private theorem hold (mk : SourcePt → List Passed → SourcePt) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (pi : PosInfo) (m : PartMove) (second : Nat) :
    Quiet act (holdRow mk prm src pt act pi m second) := by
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
private theorem branches {home : String → ActId} {c : Prop} [Decidable c] {a b : Row SourcePt}
    (yes : c → Before home a) (no : ¬ c → Before home b) : Before home (if c then a else b) := by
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
    Before (fun _ => act) (stmtRow mk prm src info pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated]
  refine branches (fun _ => ?_) (fun _ => ?_)
  share_cases

private theorem listed (mk : SourcePt → List Passed → SourcePt) (prm : RowParams) (src : Source)
    (pt : SourcePt) (act : ActId) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    Before (fun _ => act) (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  simp only [callRow]
  share_cases

private theorem source (mk : SourcePt → List Passed → SourcePt) (prm : RowParams) (src : Source)
    (info : PosLookup) (pt : SourcePt) (act : ActId) : Before (fun _ => act) (sourceRowWith mk prm src info pt act) := by
  unfold sourceRowWith
  repeat' first
    | exact .apart (.outside _)
    | exact statement _ _ _ _ _ _ _ _
    | exact .apart (hold _ _ _ _ _ _ _ _)
    | exact listed _ _ _ _ _ _ _ _ _
    | dsimp only
    | split

private theorem plain (c : SiteCode) (pt : SourcePt) (act : ActId) :
    Before (fun _ => act) (c.plainRow pt act) := by
  unfold SiteCode.plainRow
  repeat' first
    | exact source _ _ _ _ _ _
    | exact .apart (loopHeaderRow_finishes (fun _ => trivial) _ _ _)
    | exact .apart (loopEndRow_finishes (fun _ => trivial) _ _ _)
    | exact .apart (edge_finishes (fun _ => trivial) (fun _ _ _ _ => trivial))
    | split

private theorem relocate (w : MemberAt) (act : ActId) {has : ObjId → Prop} (c : Control SourcePt)
    (h : Needs (fun _ => act) has c) : Needs (w.home act) has (w.control act c) := by
  cases c <;> try exact True.intro
  case create =>
    obtain ⟨x, rfl⟩ := h
    exact ⟨x, by simp [MemberAt.place, Place.binding]⟩
  case share =>
    obtain ⟨seen, x, rfl⟩ := h
    exact ⟨seen, x, by simp [MemberAt.place, Place.binding]⟩

private theorem member (w : MemberAt) (act : ActId) {row : Row SourcePt}
    (h : Before (fun _ => act) row) : Before (w.home act) (w.row act row) := by
  induction h with
  | read p k _ ih => exact .read _ _ ih
  | consume p k _ ih => exact .consume _ _ ih
  | apart ends => exact .apart (w.row_finishes act (relocate w act) ends)
  | select p k ends =>
    exact .select _ _ fun h => w.row_finishes act (relocate w act) (ends h)

abbrev Located (pt : SourcePt) (act : ActId) (row : Row SourcePt) : Prop :=
  Before (fun _ => act) row ∨ ∃ w : MemberAt, pt.caller = some (.member w) ∧ Before (w.home act) row

private theorem atPoint (c : SiteCode) (pt : SourcePt) (act : ActId) :
    Located pt act (Code.rowAt c pt act) := by
  refine c.rowAt_cases pt act (K := Located pt act) ?_ (.inl (source _ _ _ _ _ _))
    (fun _ => .inl (plain _ _ _)) (.inl (.apart (.finish _ trivial)))
    (fun w => .inl (.apart (w.handBack_finishes act trivial))) ?_
    (fun w caller _ => .inr ⟨w, caller, member w act (plain _ _ _)⟩)
  · intro s _
    left
    unfold siteRow
    dsimp only
    repeat' first
      | exact .apart (.outside _)
      | exact .apart (.finish _ trivial)
      | exact .apart (readRefs_finishes _ (fun _ => .finish _ trivial) _ _)
      | split
  intro caller _ _ _
  left
  exact .apart (memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => trivial)

private theorem targets {home : String → ActId} {row : Row SourcePt} (shape : Before home row)
    {pt : SourcePt} {act : ActId}
    (loc : ∀ x, home x = act ∨ ∃ w : MemberAt, pt.caller = some (.member w) ∧ home x = w.home act x) :
    RowFinishes (ObjectTarget pt act) row := by
  have lift : ∀ {has : ObjId → Prop} c, Needs home has c → ObjectTarget pt act c := by
    intro has c h
    have place : ∀ x, Place.binding (home x) x = Place.binding act x ∨
        ∃ w : MemberAt, pt.caller = some (.member w) ∧
          Place.binding (home x) x = Place.binding (w.home act x) x := by
      intro x
      rcases loc x with eq | ⟨w, caller, eq⟩
      · exact .inl (by rw [eq])
      · exact .inr ⟨w, caller, by rw [eq]⟩
    cases c <;> try exact True.intro
    case create => obtain ⟨x, rfl⟩ := h; exact ⟨x, place x⟩
    case share => obtain ⟨_, x, rfl⟩ := h; exact ⟨x, place x⟩
  induction shape with
  | read p k _ ih => exact .read p k ih
  | consume p k _ ih => exact .consume p k ih
  | apart ends => exact ends.mono lift
  | select p k ends => exact .read p k fun h => (ends h).mono lift

private theorem stored {home : String → ActId} {row : Row SourcePt} (shape : Before home row) {r : StrandReach}
    {o : ObjId} {dest : Place} {next : SourcePt} {s t : Store} {acc events : List RowEvent}
    (ran : execRow r row s acc = .ok t events (.share o dest next)) :
    ∃ p, HandleLeaves.Leaf s o p := by
  induction shape generalizing s acc with
  | apart quiet => exact False.elim (own_execRow_finishes r quiet ran).1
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
      have value : h = .owned (.handle o) := (own_execRow_finishes r (ends h) ran).1
      exact ⟨p.redirectBy r.redirect, got.trans (congrArg some value)⟩
    · cases ran

end ShareRead

theorem shareSource {code : Started SiteCode} {r : StrandReach} {pt : SourcePt} {act : ActId}
    {s t : Store} {events : List RowEvent} {o : ObjId} {dest : Place} {next : SourcePt}
    (path : RowPrefix r (Code.rowAt code pt act) s (.finish (.share o dest next)) t events) :
    ∃ place, s.get? place = some (.owned (.handle o)) := by
  have ran : execRow r (Code.rowAt code.code pt act) s [] = .ok t events (.share o dest next) :=
    (CutRow.path_runs path).trans (by rw [execRow])
  rcases ShareRead.atPoint code.code pt act with shape | ⟨_, _, shape⟩ <;>
    exact ShareRead.stored shape ran

theorem objectTarget {code : Started SiteCode} {r : StrandReach} {pt : SourcePt} {act : ActId}
    {s t : Store} {events : List RowEvent} {ctl : Control SourcePt}
    (path : RowPrefix r (Code.rowAt code pt act) s (.finish ctl) t events) :
    ObjectTarget pt act ctl := by
  have ran : execRow r (Code.rowAt code.code pt act) s [] = .ok t events ctl :=
    (CutRow.path_runs path).trans (by rw [execRow])
  refine own_execRow_finishes (Q := ObjectTarget pt act) r ?_ ran
  rcases ShareRead.atPoint code.code pt act with shape | ⟨w, caller, shape⟩
  · exact ShareRead.targets shape (fun _ => .inl rfl)
  · exact ShareRead.targets shape (fun _ => .inr ⟨w, caller, rfl⟩)

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.shareSource

#print axioms Kernel.MemberEntry.objectTarget
