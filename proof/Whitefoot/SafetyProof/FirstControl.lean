module

public import Whitefoot.SafetyProof.FirstLaunch
public import Whitefoot.OwnProofs.AtomicEnds
public import Whitefoot.RowReasons.Sites

@[expose] public section


namespace Kernel.MemberEntry
open CallProof

def InitialPhase (n : Nat) : Prop := n ≠ 7 ∧ n ≠ 12 ∧ n ≠ 4 ∧ n ≠ 9

/-- Entering the body of a counted loop can reach a join, its first
statement, or the loop continuation if the body has no runnable statement. -/
private theorem loopPhase {fn : SourceFn} {pos : SPos} {pi : PosInfo} {a : Arrival}
    (info : posInfo fn pos = some pi) (prod : pi.stmt.prod = "for_stmt")
    (into : enterWith fn.body pos 0 = some a) : InitialPhase a.1.2 := by
  unfold posInfo at info
  obtain ⟨t, here, rfl⟩ := Option.map_eq_some_iff.mp info
  change t.stmt.prod = "for_stmt" at prod
  unfold enterWith resumeAtWith at into
  rw [resumeCore] at into
  cases block : blockAt fn.body (pos ++ [0]) with
  | none => simp [block] at into
  | some ss =>
    simp only [block, List.getLast?_append, List.getLast?_singleton, Option.some_or,
      List.dropLast_concat, here, Option.map_some, prod, ↓reduceIte] at into
    cases key : firstRunnable (ss.drop 0) 0 <;>
      simp only [key] at into <;> split at into <;> cases into <;>
      simp [InitialPhase]

/-- A relocated first point carries exactly the names selected at the
starter's frame. A direct call entry has no member table. -/
def LaunchNames (g : Frame SourcePt) (point : SourcePt) : Prop :=
  ∀ w, point.caller = some (.member w) →
    ∃ names, w.seen = seenNames g.point.inside g.act names

private theorem nextPhase (w : MemberAt) (pt : SourcePt) (h : InitialPhase pt.phase)
    {g : Frame SourcePt} (seen : ∃ names, w.seen = seenNames g.point.inside g.act names) :
    InitialPhase (w.next pt).phase ∧ LaunchNames g (w.next pt) := by
  unfold MemberAt.next
  split
  · split
    · exact ⟨h, fun _ eq => by cases eq⟩
    · exact ⟨h, fun _ eq => by cases eq; exact seen⟩
  · exact ⟨show InitialPhase memberReturnPhase from by unfold InitialPhase; decide,
      fun _ eq => by cases eq; exact seen⟩

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

private theorem launchPhase (formed : SitesFormed code.code)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (e : SourcePt × List (String × Held)) (mem : e ∈ es) :
    InitialPhase e.1.phase ∧ LaunchNames g e.1 := by
  obtain ⟨site, hit, ⟨fn, found, launch⟩, _, row⟩ := batch.source
  obtain ⟨fn', found', _, sound⟩ := formed site (List.mem_of_find?_eq_some hit)
  obtain rfl := Option.some.inj (found.symm.trans found')
  cases form : site.form with
  | run =>
    simp only [form] at launch sound
    obtain ⟨_, made, each⟩ := RowReasons.mapM_ok_each (sound.2.2.1 g.point.inside g.act g.point.refs)
    rw [launch] at made
    cases made
    obtain ⟨_, _, eq⟩ := each e mem
    obtain ⟨_, _, ⟨_, _, entry⟩ | entry⟩ := RowReasons.siteMember_entry eq
    · rw [entry]
      exact ⟨show InitialPhase 0 from by unfold InitialPhase; decide, fun _ eq => by cases eq⟩
    · rw [entry]
      exact nextPhase _ _ (show InitialPhase 0 from by unfold InitialPhase; decide) ⟨_, rfl⟩
  | loop | certified =>
    simp only [form] at sound
    obtain ⟨pi, info, prod, body⟩ := sound
    obtain ⟨⟨first, passed⟩, into⟩ := Option.isSome_iff_exists.mp body
    have phase := loopPhase info prod into
    change code.code.rowAt g.point g.act = _ at row
    simp only [SiteCode.rowAt, hit, siteRow, found, form, info, into] at row
    cases role : g.point.caller with
    | none => rw [role] at row; cases row
    | some caller =>
      rw [role] at row
      cases caller with
      | call | member => cases row
      | launch range refs inside =>
        cases range with
        | none => cases row
        | some bounds =>
          obtain ⟨lo, hi⟩ := bounds
          cases row
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
          exact nextPhase _ _ phase ⟨_, rfl⟩

theorem launchNames (formed : SitesFormed code.code)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (e : SourcePt × List (String × Held)) (mem : e ∈ es) : LaunchNames g e.1 :=
  (launchPhase formed batch e mem).2

private theorem plain (c : SiteCode) (pt : SourcePt) (act : ActId) (h : InitialPhase pt.phase) :
    RowFinishes AtomicEnds.Stays (c.plainRow pt act) := by
  refine c.plainRow_finishes pt act ?_ (fun _ => True.intro) (fun _ _ _ _ => True.intro)
  rcases AtomicEnds.sourceRow_ends (fun q _ => q) c.base.params c.base.source posInfo pt act with ok | ⟨bad, _⟩
  · exact ok
  · exact (bad.elim h.1 h.2.1).elim

private theorem relocated (w : MemberAt) (act : ActId) {row : Row SourcePt}
    (h : RowFinishes AtomicEnds.Stays row) : RowFinishes AtomicEnds.Stays (w.row act row) := by
  induction h with
  | read _ _ _ ih => exact .read _ _ ih
  | consume _ _ _ ih => exact .consume _ _ ih
  | write _ _ _ _ ih => exact .write _ _ _ ih
  | claim _ _ _ _ ih => exact .claim _ _ _ ih
  | outside => exact .outside _
  | finish ctl ok =>
    cases ctl
    case tail => exact .outside _
    case atomicEnd => exact False.elim ok
    all_goals exact .finish _ True.intro

private theorem noEnd (c : SiteCode) (pt : SourcePt) (act : ActId) (h : InitialPhase pt.phase) :
    RowFinishes AtomicEnds.Stays (Code.rowAt c pt act) := by
  refine c.rowAt_cases pt act (fun _ site => ?_) ?_ (fun _ => plain c pt act h)
    (.finish _ True.intro) (fun w => w.handBack_finishes act True.intro)
    (fun _ _ _ _ => memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => True.intro)
    (fun w _ _ => relocated w act (plain c.marking _ act h))
  · apply (RowReasons.siteRow_controls site act).mono
    rintro _ (⟨_, _, _, rfl⟩ | ⟨_, rfl, _⟩) <;> exact True.intro
  · rcases AtomicEnds.sourceRow_ends (fun q _ => q) c.base.params c.base.source posInfo pt act with ok | ⟨bad, _⟩
    · exact ok
    · exact (bad.elim h.1 h.2.1).elim

theorem Edge.firstPoint {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {m u b : Machine SourcePt} {s : StrandId}
    (edge : Edge code env J views m u b s y k)
    (formed : SitesFormed code.code)
    (lookup : b.strand? y = some child) (frames : child.frames = [f]) :
    f.point.OfMember ∧ InitialPhase f.point.phase := by
  obtain ⟨ms, p, j, run, last, lt, cut, post⟩ := edge.history
  subst m u b
  obtain ⟨_, st, g, es, cs, q, _, L, batch⟩ := edge.indexed ms p j run rfl lt rfl rfl
  have chosen := List.getElem?_eq_getElem L.index
  have found := (batch.batch.children k.index _ chosen).2
  rw [L.id] at lookup
  have same := Option.some.inj (lookup.symm.trans found)
  rw [same] at frames
  have point := congrArg (fun fs : List (Frame SourcePt) => fs.head?.map Frame.point) frames
  have eq : (es[k.index]'L.index).1 = f.point := Option.some.inj point
  have phase := (launchPhase formed batch _ (List.getElem_mem L.index)).1
  rw [eq] at phase
  obtain ⟨_, _, _, _, _, _, launches⟩ := L.site
  have own : f.point.OfMember := by
    rw [← eq]
    exact (own_execRow_finishes st.reach ((siteCode_rowsKeepFirst code.code).begins g.point g.act)
      launches) _ (List.getElem_mem L.index)
  exact ⟨own, phase⟩

theorem Edge.firstControl {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {m u b : Machine SourcePt} {s : StrandId}
    (edge : Edge code env J views m u b s y k)
    (formed : SitesFormed code.code)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {ctl : Control SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.finish ctl) t events) :
    ctl.isTail = false ∧ ∀ next, ctl ≠ .atomicEnd next := by
  obtain ⟨own, phase⟩ := edge.firstPoint formed lookup frames
  have ran : execRow child.reach (Code.rowAt code.code f.point f.act) b.store [] =
      .ok t events ctl := (CutRow.path_runs path).trans (by rw [execRow])
  have stay := own_execRow_finishes child.reach ((siteCode_rowsKeepFirst code.code).stays _ _ own) ran
  have atom := own_execRow_finishes child.reach (noEnd _ _ _ phase) ran
  constructor
  · cases ctl <;> first | rfl | exact False.elim stay
  · rintro _ rfl
    exact atom

/-- Unlike an arbitrary script, a checked source row at a reachable point
cannot end with the machine's input control. -/
theorem Edge.noInput {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {m u b : Machine SourcePt} {s : StrandId} {ty : SourceTyping}
    (edge : Edge code env J views m u b s y k)
    (checks : WaitPoints.Checks code.code ty) (tells : ViewsTellWaits code.code views)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {dest next t events}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store
      (.finish (.input dest next)) t events) : False := by
  obtain ⟨st, _, found, _, _, mode, _⟩ := edge.entry.ready
  have same := Option.some.inj (lookup.symm.trans found)
  rw [← same] at mode
  have reach := edge.reached.tail (s := .strand s) edge.step
  have on := WaitFrames.standing (WaitPoints.assignment (code := code) checks tells)
    reach child (List.mem_of_find?_eq_some lookup) f
    (by rw [Strand.facing, mode, frames]; exact List.mem_cons_self)
  have onward := SourceJoins.rowAt_onward (c := code.code) (act := f.act) (pt := f.point)
    checks.accepts checks.formed (sitesFollow_of_formed checks.formed) checks.texts on.1
  have ran : execRow child.reach (Code.rowAt code.code f.point f.act) b.store [] =
      .ok t events (.input dest next) := (CutRow.path_runs path).trans (by rw [execRow])
  exact (own_execRow_finishes child.reach onward ran).1


namespace FirstReturn

def Continues : Control SourcePt → Prop
  | .ret _ => False
  | _ => True

/- The two deferred returns are excluded by the launch phase. An
immediate return would need a return statement or a propagating let. -/
set_option maxHeartbeats 5000000 in
private theorem statement (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId)
    (f : SourceFn) (pi : PosInfo) (phase : pt.phase ≠ 4 ∧ pt.phase ≠ 9)
    (quiet : ¬ DescribeProof.CanReturn pi.stmt) :
    RowFinishes Continues (stmtRow (fun q _ => q) prm src posInfo pt act f pi) := by
  simp only [stmtRow, routeReturn, callRow, updateRow, takeUpdated, ObjectOp.apply]
  refine RowFinishes.of_ite (fun _ => ?_) (fun _ => ?_)
  repeat' first
    | exact RowFinishes.outside _
    | exact RowFinishes.finish _ True.intro
    | exact (phase.1 (by assumption)).elim
    | exact (phase.2 (by assumption)).elim
    | exact (quiet (.inl (by assumption))).elim
    | exact (quiet (.inr ⟨by assumption, Option.isSome_iff_exists.mpr ⟨_, by assumption⟩⟩)).elim
    | (apply RowFinishes.of_edge <;> intros <;> trivial)
    | (apply RowFinishes.of_targetRow <;> intros <;> trivial)
    | (apply RowFinishes.of_targetUpdateRow <;> intros <;> trivial)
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

/-- The source's row at a statement of a member returns only from the two
stages that end a return, at which no member stands. -/
theorem plainRaw {c : SiteCode} {pt : SourcePt} {w : MemberAt}
    (stay : MembersStayInRegion c) (inside : c.InMember w pt)
    (phase : ∀ f t, c.base.source.fn? pt.fn = some f → stmtAt f.body pt.pos = some t →
      pt.phase ≠ 4 ∧ pt.phase ≠ 9) (act : ActId) :
    RowFinishes Continues (c.marking.plainRow { pt with caller := none } act) := by
  refine c.marking.plainRow_finishes _ _ ?_ (fun _ => trivial) (fun _ _ _ _ => trivial)
  obtain ⟨member, near, within⟩ := inside
  let p : SourcePt := { pt with caller := none }
  change RowFinishes Continues (sourceRowOf c.marking.base.params c.base.source posInfo p act)
  unfold sourceRowOf sourceRowWith
  have caller : p.caller = none := rfl
  cases fn : c.base.source.fn? p.fn with
  | none => simp only [caller]; exact .outside _
  | some f =>
    cases info : posInfo f p.pos with
    | none => simp only [caller, info]; exact .outside _
    | some pi =>
      simp only [caller, info]
      unfold posInfo at info
      obtain ⟨t, at_, rfl⟩ := Option.map_eq_some_iff.mp info
      have phase := phase f t fn at_
      have no := WaitCalls.no_member_return stay member (near.symm.trans fn) within at_
      have quiet : ∀ {scope s}, SourceStarts.Carries scope t.stmt s → ¬ DescribeProof.CanReturn s := by
        intro scope s carries can
        apply no
        rcases can with kind | ⟨kind, rhs⟩
        · exact .inl (carries.prod.symm.trans kind)
        obtain ⟨r, found⟩ := Option.isSome_iff_exists.mp rhs
        have prod : r.prod = "propagate_let_rhs" := by simpa using List.find?_some found
        have here := carries.right (carries.prod.symm.trans kind) (List.mem_of_find?_eq_some found)
        rw [prod] at here
        exact .inr ⟨carries.prod.symm.trans kind, here⟩
      split
      · rename_i stage
        exact (no (.inl (OwedRows.listStage_return stage).1)).elim
      · split
        · exact statement _ _ _ _ _ _ phase (quiet (scope := []) (.inl rfl))
        · rename_i m moved
          split
          · exact DescribeProof.holdRow_scope fun _ => True.intro
          · refine statement _ _ _ _ _ _ ?_ (quiet (.inr ⟨m, statementMove_some moved, rfl⟩))
            change (if p.phase = afterPartMove then 0 else p.phase) ≠ 4 ∧
              (if p.phase = afterPartMove then 0 else p.phase) ≠ 9
            split
            · decide
            · exact phase

private theorem plainMember {c : SiteCode} {pt : SourcePt} {w : MemberAt}
    (stay : MembersStayInRegion c) (inside : c.InMember w pt)
    (phase : InitialPhase pt.phase) (act : ActId) :
    RowFinishes Continues (w.row act (c.marking.plainRow { pt with caller := none } act)) :=
  w.row_finishes act (Q := Continues) (fun ctl h => by cases ctl <;> exact h)
    (plainRaw stay inside (fun _ _ _ _ => phase.2.2) act)

end FirstReturn

open FirstReturn in
theorem Edge.returnShape {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {m u b : Machine SourcePt} {s : StrandId} {ty : SourceTyping}
    (edge : Edge code env J views m u b s y k)
    (checks : WaitPoints.Checks code.code ty) (tells : ViewsTellWaits code.code views)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {vs : List Owned} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store
      (.finish (.ret vs)) t events) :
    vs = [] ∧ (t = b.store ∨ ∃ w : MemberAt, f.point.caller = some (.member w) ∧
      Code.rowAt code f.point f.act = w.handBack f.act) := by
  obtain ⟨own, phase⟩ := edge.firstPoint checks.formed lookup frames
  obtain ⟨st, _, found, _, _, mode, _⟩ := edge.entry.ready
  rw [← Option.some.inj (lookup.symm.trans found)] at mode
  have reach := edge.reached.tail (s := .strand s) edge.step
  have good := (WaitFrames.standing (WaitPoints.assignment (code := code) checks tells)
    reach child (List.mem_of_find?_eq_some lookup) f
    (by rw [Strand.facing, mode, frames]; exact List.mem_cons_self)).1
  have ran : execRow child.reach (code.code.rowAt f.point f.act) b.store [] =
      .ok t events (.ret vs) := (CutRow.path_runs path).trans (by rw [execRow])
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
          exact False.elim (own_execRow_finishes child.reach
            (memberCallRow_finishes (Q := Continues) _ _ _ _ fun _ _ _ _ _ => True.intro) ran)
        · simp only [returned, ↓reduceIte, execRow] at ran
          cases ran
          exact ⟨rfl, .inl rfl⟩
      | member w =>
        simp only [role] at good
        simp only [site, role, good.1, ↓reduceIte] at ran
        by_cases last : f.point.phase = memberReturnPhase
        · have row : Code.rowAt code f.point f.act = w.handBack f.act := by
            show code.code.rowAt f.point f.act = _
            simp [SiteCode.rowAt, site, role, good.1, last]
          simp only [last, beq_self_eq_true, ↓reduceIte] at ran
          have eq := own_execRow_finishes child.reach
            (w.handBack_finishes f.act (Q := fun ctl => ctl = .ret []) rfl) ran
          exact ⟨Control.ret.inj eq, .inr ⟨w, rfl, row⟩⟩
        · have off : (f.point.phase == memberReturnPhase) = false := by simpa using last
          simp only [off, Bool.false_eq_true, ↓reduceIte] at ran
          exact False.elim (own_execRow_finishes child.reach
            (plainMember checks.stay (good.2 last).2 phase f.act) ran)

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.Edge.noInput

#print axioms Kernel.MemberEntry.Edge.firstControl

#print axioms Kernel.MemberEntry.Edge.returnShape
