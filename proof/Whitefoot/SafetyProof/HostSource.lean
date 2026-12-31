module

public import Whitefoot.SafetyProof.HostEvaluation
public import Whitefoot.SafetyProof.HostInstance

@[expose] public section

namespace Kernel.MemberEntry
open DescribeProof CallProof

namespace HostSource

variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
  {fuel : Nat} {s e : Tree} {caller : String} {t : CallTarget} {ts : List Tree}
  {resume : Option SourcePt}

def Mode (prm : RowParams) (src : Source) (caller : String) (act : ActId)
    (s : Tree) (target : CallTarget) (ts : List Tree) : Place ⊕ TargetUpdate → Prop
  | .inl d => ∃ name, d = Place.binding act name ∧
      s.prod ≠ "value_match" ∧ (s.prod ≠ "set_stmt" ∨ targetUpdateOf? prm src caller s = none)
  | .inr u => ∃ first, targetUpdateOf? prm src caller s = some u ∧ u.target = target ∧
      ts = first :: u.rest ∧ updatedPlace? first = some (u.place, u.moves) ∧ s.prod = "set_stmt"

/-- The same evaluation returns both the result position and every
argument. For an update this includes the old value of the first place. -/
def Result (prm : RowParams) (src : Source) (caller : String) (act : ActId)
    (s : Tree) (target : CallTarget) (ts : List Tree) (dest : Place) (hs : List Held)
    (w : MemberAt) (scope : List (String × String)) (fuel : Nat) (cut : Cut) : Prop :=
  ∃ mode, Mode prm src caller act s target ts mode ∧
    Gives w act cut (operands prm src act scope fuel ts mode fun x => .finish (.goto x)) (dest,hs)

private def Quiet : Control SourcePt → Prop
  | .host .. => False
  | _ => True

private def Form (prm : RowParams) (src : Source) (caller : String) (act : ActId)
    (s : Tree) (scope : List (String × String)) (fuel : Nat) (row : Row SourcePt) : Prop :=
  RowFinishes Quiet row ∨ ∃ e t ts mode resume,
    RowCall s e ∧ instanceOf? prm src caller none e = some (t, ts) ∧
    Mode prm src caller act s t ts mode ∧
    row = operands prm src act scope fuel ts mode fun v =>
      enterTarget (fun q _ => q) t v.2 v.1 resume

private theorem direct (site : RowCall s e) (inst : instanceOf? prm src caller none e = some (t, ts))
    (outside : s.prod ≠ "value_match") (ordinary : s.prod ≠ "set_stmt" ∨ targetUpdateOf? prm src caller s = none)
    {name : String} : Form prm src caller act s scope fuel
      (targetRow (fun q _ => q) prm src act scope fuel t ts (Place.binding act name) resume) :=
  Or.inr ⟨e,t,ts,.inl (Place.binding act name),resume,site,inst,⟨name,rfl,outside,ordinary⟩,rfl⟩

private theorem tuple (kind : s.prod = "let_stmt")
    (form : (formOf s).map (·.2) = some "tuple")
    (found : ((s.kids.find? (·.prod == "call")).bind fun c => instanceOf? prm src caller none (.node "expr" [c])) =
      some (t, ts)) {name : String} : Form prm src caller act s scope fuel
      (targetRow (fun q _ => q) prm src act scope fuel t ts (Place.binding act name) resume) := by
  obtain ⟨c, call, inst⟩ := Option.bind_eq_some_iff.mp found
  exact direct (.tuple kind form call) inst (by rw [kind]; decide) (.inl (by rw [kind]; decide))

private theorem update {u : TargetUpdate} (kind : s.prod = "set_stmt")
    (found : targetUpdateOf? prm src caller s = some u) : Form prm src caller act s scope fuel
      (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  obtain ⟨expr, first, atStmt, inst, updated, _⟩ := CallTaken.target_update found
  exact .inr ⟨expr,u.target,first :: u.rest,.inr u,resume,.assigned kind atStmt,inst,
    ⟨first,found,rfl,rfl,updated,kind⟩,rfl⟩

private theorem formIte {c : Prop} [Decidable c] {x y : Row SourcePt}
    (yes : c → Form prm src caller act s scope fuel x)
    (no : ¬c → Form prm src caller act s scope fuel y) :
    Form prm src caller act s scope fuel (if c then x else y) := by
  split
  · exact yes (by assumption)
  · exact no (by assumption)

set_option maxHeartbeats 5000000 in
private theorem statement (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (f : SourceFn) (pi : PosInfo) :
    Form prm src pt.fn act pi.stmt pi.scope pi.fuel (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated, ObjectOp.apply]
  refine formIte (fun _ => ?_) (fun _ => ?_)
  repeat' first
    | (left; exact RowFinishes.outside _)
    | (left; exact RowFinishes.finish _ True.intro)
    | (left; apply RowFinishes.of_edge <;> intros <;> trivial)
    | exact RowFinishes.outside _
    | exact RowFinishes.finish _ True.intro
    | (apply RowFinishes.of_edge <;> intros <;> trivial)
    | (with_reducible show Form _ _ _ _ _ _ _ (targetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact direct (.tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
             (by assumption)
             (by rw [show pi.stmt.prod = "let_stmt" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "let_stmt" from by assumption]; decide))
         | exact direct (.value (by assumption) (by assumption) (by assumption)) (by assumption)
             (by rw [show pi.stmt.prod = "let_stmt" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "let_stmt" from by assumption]; decide))
         | exact direct (.bound (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
             (by rw [show pi.stmt.prod = "let_stmt" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "let_stmt" from by assumption]; decide))
         | exact direct (.passed (by assumption) (by assumption) (by assumption) (by assumption))
             (by assumption)
             (by rw [show pi.stmt.prod = "let_stmt" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "let_stmt" from by assumption]; decide))
         | exact direct (.tested (.inl (by assumption)) (by assumption)) (by assumption)
             (by rw [show pi.stmt.prod = "if_stmt" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "if_stmt" from by assumption]; decide))
         | exact direct (.tested (.inr (.inl (by assumption))) (by assumption)) (by assumption)
             (by rw [show pi.stmt.prod = "match_stmt" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "match_stmt" from by assumption]; decide))
         | exact direct (.tested (.inr (.inr (.inl (by assumption)))) (by assumption)) (by assumption)
             (by rw [show pi.stmt.prod = "value_if" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "value_if" from by assumption]; decide))
         | exact direct (.assigned (by assumption) (by assumption)) (by assumption)
             (by rw [show pi.stmt.prod = "set_stmt" from by assumption]; decide) (.inr (by assumption))
         | exact direct (.given (by assumption) (by assumption)) (by assumption)
             (by rw [show pi.stmt.prod = "give_stmt" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "give_stmt" from by assumption]; decide))
         | exact direct (.alone (by assumption) (by assumption)) (by assumption)
             (by rw [show pi.stmt.prod = "expr_stmt" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "expr_stmt" from by assumption]; decide))
         | exact direct (.returned (by assumption) (by assumption)) (by assumption)
             (by rw [show pi.stmt.prod = "return_stmt" from by assumption]; decide)
             (.inl (by rw [show pi.stmt.prod = "return_stmt" from by assumption]; decide))
         | exact tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption))
    | (with_reducible show Form _ _ _ _ _ _ _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact update (by assumption) (by assumption))
    | (left; apply RowFinishes.of_startTargetRow <;> intros <;> trivial)
    | (left; apply RowFinishes.of_tailRow <;> intros <;> trivial)
    | (left; apply RowFinishes.of_propagateCont <;> intro)
    | (left; apply RowFinishes.of_takeHeld; intro)
    | (left; apply RowFinishes.of_takeOne; intro)
    | (left; apply RowFinishes.of_writeAll)
    | (left; apply RowFinishes.write)
    | (left; apply RowFinishes.consume; intro)
    | (left; apply RowFinishes.read; intro)
    | (left; apply RowFinishes.of_withArgs; intro)
    | (left; with_reducible refine RowFinishes.of_withHandles ?_; intro)
    | (left; apply RowFinishes.of_withPlace; intro)
    | (left; apply RowFinishes.of_withAtom; intro)
    | (left; apply RowFinishes.of_withExpr; intro)
    | (left; apply RowFinishes.of_withExprs; intro)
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


def ScopeAt (pi : PosInfo) (pt : SourcePt) (s : Tree) (scope : List (String × String)) : Prop :=
  (s = pi.stmt ∧ scope = pi.scope) ∨ ∃ m, partMove? pi.scope pi.stmt = some m ∧
    s = m.stmt ∧ scope = m.names pt.pos ++ pi.scope ∧ pt.phase ≠ 0

private def AtRow (c : SiteCode) (pt : SourcePt) (act : ActId) (row : Row SourcePt) : Prop :=
  RowFinishes Quiet row ∨ ∃ f pi s scope, c.base.source.fn? pt.fn = some f ∧
    posInfo f pt.pos = some pi ∧ ScopeAt pi pt s scope ∧
    Form c.marking.base.params c.base.source pt.fn act s scope pi.fuel row

private theorem source {c : SiteCode} {pt : SourcePt} {w : MemberAt}
    (stay : MembersStayInRegion c) (inside : c.InMember w pt) (act : ActId) :
    AtRow c pt act (sourceRowOf c.marking.base.params c.base.source posInfo { pt with caller := none } act) := by
  obtain ⟨member, near, within⟩ := inside
  let p : SourcePt := { pt with caller := none }
  change AtRow c pt act (sourceRowOf c.marking.base.params c.base.source posInfo p act)
  unfold sourceRowOf sourceRowWith
  have caller : p.caller = none := rfl
  cases fn : c.base.source.fn? p.fn with
  | none => simp only [caller]; exact .inl (.outside _)
  | some f =>
    cases info : posInfo f p.pos with
    | none => simp only [caller, info]; exact .inl (.outside _)
    | some pi =>
      simp only [caller, info]
      split
      · rename_i stage
        unfold posInfo at info
        obtain ⟨t, here, rfl⟩ := Option.map_eq_some_iff.mp info
        exact (WaitCalls.no_member_return stay member (near.symm.trans fn) within here
          (.inl (OwedRows.listStage_return stage).1)).elim
      · split
        · exact .inr ⟨f,pi,_,_,fn,info,.inl ⟨rfl,rfl⟩,statement _ _ p act f pi⟩
        · rename_i m moved
          split
          · left; exact holdRow_scope fun _ => True.intro
          · exact .inr ⟨f,pi,_,_,fn,info,.inr ⟨m,moved,rfl,rfl,by assumption⟩,statement c.marking.base.params c.base.source
            {p with phase := if p.phase = afterPartMove then 0 else p.phase} act f
            {pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope}⟩

private theorem plain {c : SiteCode} {pt : SourcePt} {w : MemberAt}
    (stay : MembersStayInRegion c) (inside : c.InMember w pt) (act : ActId) :
    AtRow c pt act (c.marking.plainRow { pt with caller := none } act) := by
  have h := source stay inside act
  unfold SiteCode.plainRow
  split
  · exact h
  · split
    · exact .inl (loopHeaderRow_finishes (fun _ => True.intro) _ _ _)
    · split
      · exact .inl (loopEndRow_finishes (fun _ => True.intro) _ _ _)
      · split
        · exact .inl (edge_finishes (fun _ => True.intro) (fun _ _ _ _ => True.intro))
        · exact h

end HostSource

open HostSource

def HostSource.AtPoint (c : SiteCode) (pt : SourcePt) (act : ActId) (w : MemberAt)
    (cut : HostSource.Cut) : Control SourcePt → Prop
  | .host fn args waits dest ps _ =>
    ∃ f pi s scope, c.base.source.fn? pt.fn = some f ∧ posInfo f pt.pos = some pi ∧
      ScopeAt pi pt s scope ∧
      ∃ e t ts writes hs xs, RowCall s e ∧
        instanceOf? c.base.params c.base.source pt.fn none e = some (t, ts) ∧
        t.kind = .host fn writes false ∧ t.waits = waits ∧ passArgs t.params hs = .ok xs ∧
        Result c.marking.base.params c.base.source pt.fn act s t ts dest hs w scope pi.fuel cut ∧
        (hs.filterMap fun | .owned v => some v | _ => none) = args ∧
        writes.flatMap (fun x => (((boundArgs (referencesOf t.params) xs).lookup x).bind
          (·.targets)).getD []) = ps
  | _ => True

private theorem finishAt {c : SiteCode} {pt : SourcePt} {act : ActId} {w : MemberAt}
    {row : Row SourcePt} {r u t events fn args dest ps q}
    (form : AtRow c pt act row)
    (ran : execRow r (w.row act row) u [] = .ok t events (.host fn args false dest ps q)) :
    ∃ d ws n, AtPoint c pt act w ⟨r,u,t,events⟩ (.host fn args false d ws n) ∧
      w.place act d = dest ∧ ws.map (w.place act) = ps ∧ w.next n = q := by
  have impossible (quiet : RowFinishes Quiet row) : False := by
    obtain ⟨ctl, no, eq⟩ := own_execRow_finishes r
      (w.row_finishes act (Q' := fun out => ∃ ctl, Quiet ctl ∧ w.control act ctl = out)
        (fun ctl h => ⟨ctl,h,rfl⟩) quiet) ran
    cases ctl <;> cases eq
    exact no
  rcases form with quiet | ⟨f,pi,s,scope,hf,hpi,carried,quiet | ⟨e,target,ts,mode,resume,site,inst,shape,eq⟩⟩
  · exact (impossible quiet).elim
  · exact (impossible quiet).elim
  rw [eq] at ran
  obtain ⟨⟨d,hs⟩,v,es,gave,finish⟩ := evaluated _ _ _ _ _ _ _ _ _ ran
  change execRow r (w.row act (enterTarget (fun q _ => q) target hs d resume)) v es = _ at finish
  unfold enterTarget withPassed at finish
  split at finish
  · rename_i xs pass
    cases resume with
    | none => simp [MemberAt.row,execRow] at finish
    | some n =>
      cases kind : target.kind with
      | supplied => simp [kind,MemberAt.row,execRow,MemberAt.control] at finish
      | host name writes ends =>
        cases ends with
        | true =>
          simp only [kind, ↓reduceIte] at finish
          split at finish <;> simp [MemberAt.row,execRow,MemberAt.control] at finish
        | false =>
          simp only [kind, Bool.false_eq_true, ↓reduceIte, MemberAt.row,execRow,MemberAt.control,
            RowResult.ok.injEq, Control.host.injEq] at finish
          obtain ⟨rfl,rfl,rfl,rfl,waits,rfl,rfl,rfl⟩ := finish
          exact ⟨d,_,n,⟨f,pi,s,scope,hf,hpi,carried,e,target,ts,writes,hs,xs,site,inst,kind,waits,
            pass,⟨mode,shape,gave⟩,rfl,rfl⟩,rfl,rfl,rfl⟩
  · simp [MemberAt.row,execRow] at finish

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
      AtPoint code.code f.point f.act w ⟨child.reach,b.store,t,events⟩ (.host fn args false original writes next) ∧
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
          obtain ⟨d,ws,n,atPt,place,places,next⟩ :=
            finishAt (HostSource.plain checks.stay (good.2 last).2 f.act) ran
          exact ⟨w,d,ws,n,rfl,atPt,place,places,next⟩

#print axioms Edge.hostSource

end Kernel.MemberEntry
