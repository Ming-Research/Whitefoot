module

public import Whitefoot.DescribeProof.MemberQueue
public import Whitefoot.DescribeProof.MemberSavedRows
public import Whitefoot.SourceRowsProof

/-!
# Physical roots of releases produced by rows

The reader supplies releases of names leaving scope. The construct table
also builds releases directly for displaced values and discarded results.
A member keeps only its share of a scope exit and cannot tail-transfer.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open RowsAlong RowReasons SourceJoins

def Slots (a : ActId) (rel : List (Place × (Owned → List ObjId))) :=
  ∀ e ∈ rel, ∃ n, e.1.root = .binding a n

def LocalSlots (a : ActId) : Control SourcePt → Prop
  | .scopeExit _ rel _ | .tail _ _ rel => Slots a rel
  | _ => True

variable {prm : RowParams} {src : Source} {a : ActId}

private theorem releases (rd : ReaderFollows prm) (q : SourcePt) (gone : List String) :
    Slots a (prm.release q a gone) :=
  fun _ mem => releaseRoot (pt := q) (gone := gone) rd (.inl rfl) mem

private theorem one {p : Place} {w : Owned → List ObjId} {n : String}
    (slot : p.root = .binding a n) : Slots a [(p,w)] := by
  intro e he
  cases List.mem_singleton.mp he
  exact ⟨n, slot⟩

private theorem discarded {ns : List String} {ws : List (Owned → List ObjId)}
    {e : Place × (Owned → List ObjId)} (mem : e ∈ (ns.map (Place.binding a)).zip ws) :
    ∃ n, e.1.root = .binding a n := by
  obtain ⟨n, _, eq⟩ := List.mem_map.mp (List.of_mem_zip mem).1
  exact ⟨n, congrArg Place.root eq.symm⟩

set_option maxHeartbeats 4000000 in
private theorem statement (rd : ReaderFollows prm) (pt : SourcePt) (f : SourceFn) (pi : PosInfo) :
    RowFinishes (LocalSlots a) (stmtRow (fun q _ => q) prm src posInfo pt a f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated, takeParts, withCovered, ObjectOp.apply]
  refine RowFinishes.of_ite (fun _ => ?_) (fun _ => ?_)
  repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | exact .finish _ (releases rd _ _)
    | exact .finish _ (one rfl)
    | exact RowFinishes.of_tailRow fun _ gone => releases rd pt gone
    | (apply RowFinishes.of_edge (fun _ => True.intro)
       intro _ _ _ owed e he
       rcases owed e he with own | ⟨q, gone, mem⟩
       · first
         | (cases own; done)
         | exact discarded own
         | (obtain rfl := List.mem_singleton.mp own; exact ⟨_, rfl⟩)
         | (obtain ⟨p, given, _, rfl⟩ := TakenParts.covering_some (by assumption)
            exact coveredRoot rd given own)
       · exact releases rd q gone e mem)
    | exact RowFinishes.of_targetRow (fun _ _ _ _ => True.intro)
        (fun _ _ _ _ _ _ => True.intro) (fun _ _ _ _ => True.intro)
    | exact RowFinishes.of_targetUpdateRow (fun _ _ _ _ => True.intro)
        (fun _ _ _ _ _ _ => True.intro) (fun _ _ _ _ => True.intro)
    | exact RowFinishes.of_startTargetRow (fun _ _ _ _ _ => True.intro)
    | (apply RowFinishes.of_propagateCont <;> intro)
    | (apply RowFinishes.of_takeHeld; intro)
    | (apply RowFinishes.of_takeOne; intro)
    | apply RowFinishes.of_writeAll
    | apply RowFinishes.write
    | (apply RowFinishes.consume; intro)
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (with_reducible refine RowFinishes.of_withHandles ?_; intro)
    | (apply RowFinishes.of_withPlace; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | (apply RowFinishes.of_withExprs; intro)
    | dsimp only
    | split

private theorem heldRow (rd : ReaderFollows prm) (pt : SourcePt) (pi : PosInfo) (m : PartMove) (second : Nat) :
    RowFinishes (LocalSlots a) (holdRow (fun q _ => q) prm src pt a pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · rename_i rest left
    generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ (fun _ he => releaseRoot rd (.inr left) he)
    | cons entry _ ih =>
      obtain ⟨x, v⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun h => .write _ h _ ih

private theorem listed (rd : ReaderFollows prm) (pt : SourcePt) (pi : PosInfo) (es : List Tree)
    (i : Nat) (second : Bool) :
    RowFinishes (LocalSlots a) (listRow (fun q _ => q) prm src pt a pi es i second) := by
  unfold listRow
  simp only [callRow, ObjectOp.apply]
  repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | exact heldRow rd _ _ _ _
    | exact RowFinishes.of_targetRow (fun _ _ _ _ => True.intro)
        (fun _ _ _ _ _ _ => True.intro) (fun _ _ _ _ => True.intro)
    | apply RowFinishes.write
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | dsimp only
    | split

private theorem plainSlots {c : SiteCode} (rd : ReaderFollows c.base.params) (pt : SourcePt) (act : ActId) :
    RowFinishes (LocalSlots act) (c.plainRow pt act) := by
  refine c.plainRow_finishes pt act ?_ (fun _ => True.intro) ?_
  · unfold sourceRowOf sourceRowWith
    repeat' first
      | exact .outside _
      | exact listed rd _ _ _ _ _
      | exact heldRow rd _ _ _ _
      | exact statement rd _ _ _
      | split
  · intro _ _ _ origin e he
    obtain ⟨q, gone, mem⟩ := origin e he
    exact releases rd q gone e mem

def ReleaseSlots (a : ActId) : Control SourcePt → Prop
  | .scopeExit _ rel q => ∀ e ∈ rel, ∃ n, e.1.root = .binding (homeIn q.inside a n) n
  | .tail _ _ rel => Slots a rel
  | _ => True

private theorem movedSlots (w : MemberAt) {r : Row SourcePt} (h : RowFinishes (LocalSlots a) r) :
    RowFinishes (ReleaseSlots a) (w.row a r) := by
  induction h with
  | read p k _ ih => exact .read _ _ ih
  | consume p k _ ih => exact .consume _ _ ih
  | write p v n _ ih => exact .write _ _ _ ih
  | claim p u k _ ih => exact .claim _ _ _ ih
  | outside => exact .outside _
  | finish c hc =>
    cases c
    case tail => exact .outside _
    case scopeExit ends rel q =>
      refine .finish _ ?_
      intro e he
      obtain ⟨d, kept, rfl⟩ := List.mem_map.mp he
      obtain ⟨n, root⟩ := hc d (List.mem_filter.mp kept).1
      exact ⟨n, by simp [MemberAt.place, root, next_inside, homeIn]⟩
    all_goals exact .finish _ True.intro

theorem releaseSlots {b : Started SiteCode} {ty : SourceTyping} {pt : SourcePt}
    {r : StrandReach} {t u : Store} {es : List RowEvent} {ctl : Control SourcePt}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = [])
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (rd : ReaderFollows b.code.base.params) (good : b.code.Good pt)
    (ran : execRow r (Code.rowAt b pt a) t [] = .ok u es ctl) : ReleaseSlots a ctl := by
  change execRow r (b.code.rowAt pt a) t [] = _ at ran
  cases site : b.code.siteAt pt with
  | some s =>
    simp only [SiteCode.rowAt, site] at ran
    refine own_execRow_finishes (Q := ReleaseSlots a) r ?_ ran
    unfold siteRow
    dsimp only
    repeat' first
      | exact .outside _
      | exact .finish _ True.intro
      | exact readRefs_finishes _ (fun _ => .finish _ True.intro) _ _
      | split
  | none =>
    cases role : pt.caller with
    | none =>
      simp only [SiteCode.rowAt, site, role] at ran
      have slots := own_execRow_finishes r (plainSlots (c := b.code) rd pt a) ran
      have ends := (plainRow_ends texts role (fun _ _ _ fn info rows =>
        rows_stand accepts texts once (good_steady good role) fn info rows) a).exec ran
      cases ctl
      case scopeExit ends_ rel q =>
        have bare : q.inside = none := by
          have h : Bare b.code q := ends
          rcases h with plain | ⟨_, _, plain, _⟩ <;> simp [SourcePt.inside, plain]
        simp only [ReleaseSlots, bare]
        exact slots
      all_goals exact slots
    | some who =>
      cases who with
      | call =>
        rcases call_row accepts texts once good role ran with rfl | ⟨_, _, _, rfl, _⟩ <;> trivial
      | launch => simp [SiteCode.Good, role, site] at good
      | member w =>
        have placed := good.placed
        simp only [SiteCode.Placed, role] at placed
        simp only [SiteCode.rowAt, site, role, placed, ↓reduceIte] at ran
        split at ran
        · exact own_execRow_finishes r (w.handBack_finishes (Q := ReleaseSlots a) a True.intro) ran
        · exact own_execRow_finishes r (movedSlots w (plainSlots (c := b.code.marking) rd.marking _ a)) ran

#print axioms releaseSlots

end Kernel.DescribeProof.MemberStacks
