module

public import Whitefoot.SafetyProof.HostCut
public import Whitefoot.SafetyProof.HostInstance

@[expose] public section

namespace Kernel.MemberEntry
open DescribeProof CallProof

namespace HostSource

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
  {fuel : Nat} {s e : Tree} {caller : String} {t : CallTarget} {ts : List Tree}
  {resume : Option SourcePt}

/-- A normal result has a binding. An update enters with the old
destination value at the head, ahead of the remaining operands. -/
def Result (prm : RowParams) (src : Source) (caller : String) (act : ActId)
    (s : Tree) (target : CallTarget) (ts : List Tree) (dest : Place) (hs : List Held) : Prop :=
  (∃ name, dest = Place.binding act name) ∨
  ∃ u first v rest, targetUpdateOf? prm src caller s = some u ∧ u.target = target ∧
    ts = first :: u.rest ∧ updatedPlace? first = some (u.place, u.moves) ∧ hs = v :: rest

def Recorded (prm : RowParams) (src : Source) (caller : String) (act : ActId)
    (s : Tree) : Control SourcePt → Prop
  | .host fn args waits dest ps _ =>
    ∃ e t ts writes hs xs, RowCall s e ∧ instanceOf? prm src caller none e = some (t, ts) ∧
      t.kind = .host fn writes false ∧ t.waits = waits ∧ passArgs t.params hs = .ok xs ∧
      Result prm src caller act s t ts dest hs ∧
      (hs.filterMap fun | .owned v => some v | _ => none) = args ∧
      writes.flatMap (fun x => (((boundArgs (referencesOf t.params) xs).lookup x).bind
        (·.targets)).getD []) = ps
  | _ => True

private theorem enter (site : RowCall s e) (inst : instanceOf? prm src caller none e = some (t, ts))
    {dest hs} (result : Result prm src caller act s t ts dest hs) :
    RowFinishes (Recorded prm src caller act s) (enterTarget (fun q _ => q) t hs dest resume) :=
  finishes_enterTarget inst (fun _ _ _ _ _ => True.intro)
    (fun _ writes xs _ kind pass => ⟨e, t, ts, writes, hs, xs, site, inst, kind, rfl, pass, result, rfl, rfl⟩)
    (fun _ _ _ _ => True.intro)

private theorem direct (site : RowCall s e) (inst : instanceOf? prm src caller none e = some (t, ts))
    {name : String} : RowFinishes (Recorded prm src caller act s)
      (targetRow (fun q _ => q) prm src act scope fuel t ts (Place.binding act name) resume) :=
  RowFinishes.of_withAtoms fun _ => enter site inst (.inl ⟨_, rfl⟩)

private theorem tuple (kind : s.prod = "let_stmt")
    (form : (formOf s).map (·.2) = some "tuple")
    (found : ((s.kids.find? (·.prod == "call")).bind fun c => instanceOf? prm src caller none (.node "expr" [c])) =
      some (t, ts)) {name : String} : RowFinishes (Recorded prm src caller act s)
      (targetRow (fun q _ => q) prm src act scope fuel t ts (Place.binding act name) resume) := by
  obtain ⟨c, call, inst⟩ := Option.bind_eq_some_iff.mp found
  exact direct (.tuple kind form call) inst

private theorem update {u : TargetUpdate} (kind : s.prod = "set_stmt")
    (found : targetUpdateOf? prm src caller s = some u) : RowFinishes (Recorded prm src caller act s)
      (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  obtain ⟨expr, first, atStmt, inst, updated, _⟩ := CallTaken.target_update found
  unfold targetUpdateRow takeUpdated
  refine RowFinishes.of_withPlace fun _ => ?_
  split
  · exact .consume _ _ fun v => RowFinishes.of_withAtoms fun hs =>
      enter (.assigned kind atStmt) inst (.inr ⟨u, first, v, hs, found, rfl, rfl, updated, rfl⟩)
  · exact .read _ _ fun v => RowFinishes.of_withAtoms fun hs =>
      enter (.assigned kind atStmt) inst (.inr ⟨u, first, v, hs, found, rfl, rfl, updated, rfl⟩)

set_option maxHeartbeats 5000000 in
private theorem statement (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (f : SourceFn) (pi : PosInfo) :
    RowFinishes (Recorded prm src pt.fn act pi.stmt) (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated, ObjectOp.apply]
  refine RowFinishes.of_ite (fun _ => ?_) (fun _ => ?_)
  repeat' first
    | exact RowFinishes.outside _
    | exact RowFinishes.finish _ True.intro
    | (apply RowFinishes.of_edge <;> intros <;> trivial)
    | (with_reducible show RowFinishes _ (targetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact direct (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (by assumption)
         | exact direct (.value (by assumption) (by assumption) (by assumption)) (by assumption)
         | exact direct (.bound (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact direct (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
         | exact direct (.tested (.inl (by assumption)) (by assumption)) (by assumption)
         | exact direct (.tested (.inr (.inl (by assumption))) (by assumption)) (by assumption)
         | exact direct (.tested (.inr (.inr (.inl (by assumption)))) (by assumption)) (by assumption)
         | exact direct (.assigned (by assumption) (by assumption)) (by assumption)
         | exact direct (.given (by assumption) (by assumption)) (by assumption)
         | exact direct (.alone (by assumption) (by assumption)) (by assumption)
         | exact direct (.returned (by assumption) (by assumption)) (by assumption)
         | exact tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
    | (with_reducible show RowFinishes _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact update (by assumption) (by assumption))
    | (apply RowFinishes.of_startTargetRow <;> intros <;> trivial)
    | (apply RowFinishes.of_tailRow <;> intros <;> trivial)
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

/-- A member cannot execute a return list. The other two statement
forms retain the original position even when a part move rewrites it. -/
def AtPoint (c : SiteCode) (pt : SourcePt) (act : ActId) : Control SourcePt → Prop
  | .host fn args waits dest ps next =>
    ∃ f pi s, c.base.source.fn? pt.fn = some f ∧ posInfo f pt.pos = some pi ∧
      SourceStarts.Carries pi.scope pi.stmt s ∧
      Recorded c.base.params c.base.source pt.fn act s (.host fn args waits dest ps next)
  | _ => True

private theorem plain {c : SiteCode} {pt : SourcePt} {w : MemberAt}
    (stay : MembersStayInRegion c) (inside : c.InMember w pt) (act : ActId) :
    RowFinishes (AtPoint c pt act) (c.marking.plainRow { pt with caller := none } act) := by
  refine c.marking.plainRow_finishes _ _ ?_ (fun _ => True.intro) (fun _ _ _ _ => True.intro)
  obtain ⟨member, near, within⟩ := inside
  let p : SourcePt := { pt with caller := none }
  change RowFinishes _ (sourceRowOf c.marking.base.params c.base.source posInfo p act)
  unfold sourceRowOf sourceRowWith
  have caller : p.caller = none := rfl
  cases fn : c.base.source.fn? p.fn with
  | none => simp only [caller]; exact .outside _
  | some f =>
    cases info : posInfo f p.pos with
    | none => simp only [caller, info]; exact .outside _
    | some pi =>
      simp only [caller, info]
      have lift : ∀ s, SourceStarts.Carries pi.scope pi.stmt s →
          ∀ ctl, Recorded c.marking.base.params c.base.source p.fn act s ctl → AtPoint c pt act ctl := by
        intro s carries ctl h
        cases ctl <;> first | exact True.intro | exact ⟨f, pi, s, fn, info, carries, h⟩
      split
      · rename_i stage
        unfold posInfo at info
        obtain ⟨t, here, rfl⟩ := Option.map_eq_some_iff.mp info
        exact (WaitCalls.no_member_return stay member (near.symm.trans fn) within here
          (.inl (OwedRows.listStage_return stage).1)).elim
      · split
        · exact (statement _ _ _ _ _ _).mono (lift _ (.inl rfl))
        · rename_i m moved
          split
          · exact holdRow_scope fun _ => True.intro
          · exact (statement _ _ _ _ _ _).mono (lift _ (.inr ⟨m, moved, rfl⟩))

end HostSource

open HostSource

/-- Invert the actual member finish before invoking the operand callback. -/
theorem Edge.hostSource {code : Started SiteCode} {env : Env} {Q : Type} {J : Judges Q}
    {views : SourcePt → SiteView Q} {m u b : Machine SourcePt} {s y : StrandId} {k : MemberKey}
    {child : Strand SourcePt} {f : Frame SourcePt} {ty : SourceTyping}
    (edge : Edge code env J views m u b s y k)
    (checks : WaitPoints.Checks code.code ty) (tells : ViewsTellWaits code.code views)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {fn args dest ps q t events}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store
      (.finish (.host fn args false dest ps q)) t events) :
    ∃ (w : MemberAt), ∃ original writes next, f.point.caller = some (.member w) ∧
      AtPoint code.code f.point f.act (.host fn args false original writes next) ∧
      w.place f.act original = dest ∧ writes.map (w.place f.act) = ps ∧ w.next next = q := by
  obtain ⟨own, _⟩ := edge.firstPoint checks.formed lookup frames
  obtain ⟨st, _, found, _, _, mode, _⟩ := edge.entry.ready
  rw [← Option.some.inj (lookup.symm.trans found)] at mode
  have reach := edge.reached.tail (s := .strand s) edge.step
  have good := (WaitFrames.standing (WaitPoints.assignment (code := code) checks tells)
    reach child (List.mem_of_find?_eq_some lookup) f
    (by rw [Strand.facing, mode, frames]; exact List.mem_cons_self)).1
  have ran : execRow child.reach (code.code.rowAt f.point f.act) b.store [] =
      .ok t events (.host fn args false dest ps q) := (CutRow.path_runs path).trans (by rw [execRow])
  unfold SiteCode.rowAt at ran
  cases site : code.code.siteAt f.point with
  | some entry =>
    rw [site] at ran
    rcases own_execRow_finishes child.reach (RowReasons.siteRow_controls site f.act) ran with
      ⟨_, _, _, eq⟩ | ⟨_, eq, _⟩ <;> cases eq
  | none =>
    unfold SiteCode.Good at good
    unfold SourcePt.OfMember at own
    cases role : f.point.caller with
    | none => rw [role] at own; cases own
    | some r =>
      cases r with
      | launch =>
        simp [role, site] at good
      | call a =>
        simp only [role] at good
        have run := (Bool.and_eq_true_iff.mp good.2).1
        simp only [site, role, run, ↓reduceIte] at ran
        rcases good.1 with entry | returned
        · have on : f.point.returnsMember = false := by
            simp [SourcePt.returnsMember, entry, memberReturnPhase, discardPhase]
          simp only [on, entry, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at ran
          obtain ⟨_, _, _, _, eq⟩ := own_execRow_finishes child.reach
            (memberCallRow_finishes (Q := fun ctl => ∃ e xs ds r, ctl = .call e xs ds r) _ _ _ _ fun _ _ _ _ _ => ⟨_, _, _, _, rfl⟩) ran
          cases eq
        · simp only [returned, ↓reduceIte, execRow] at ran
          cases ran
      | member w =>
        simp only [role] at good
        simp only [site, role, good.1, ↓reduceIte] at ran
        by_cases last : f.point.phase = memberReturnPhase
        · simp only [last, beq_self_eq_true, ↓reduceIte] at ran
          have eq := own_execRow_finishes child.reach
            (w.handBack_finishes f.act (Q := fun ctl => ctl = .ret []) rfl) ran
          cases eq
        · have off : (f.point.phase == memberReturnPhase) = false := by simpa using last
          simp only [off, Bool.false_eq_true, ↓reduceIte] at ran
          obtain ⟨ctl, source, eq⟩ := own_execRow_finishes child.reach
            (w.row_finishes f.act (Q' := fun out => ∃ ctl, AtPoint code.code f.point f.act ctl ∧
              w.control f.act ctl = out) (fun ctl h => ⟨ctl, h, rfl⟩)
              (HostSource.plain checks.stay (good.2 last).2 f.act)) ran
          cases ctl <;> cases eq
          exact ⟨w, _, _, _, rfl, source, rfl, rfl, rfl⟩

#print axioms Edge.hostSource

end Kernel.MemberEntry
