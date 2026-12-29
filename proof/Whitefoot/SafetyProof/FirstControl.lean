import Whitefoot.SafetyProof.FirstLaunch
import Whitefoot.OwnProofs.AtomicEnds
import Whitefoot.RowReasons

namespace Kernel.MemberEntry
open CallProof

private def InitialPhase (n : Nat) : Prop := n ≠ 7 ∧ n ≠ 12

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

private theorem nextPhase (w : MemberAt) (pt : SourcePt) (h : InitialPhase pt.phase) :
    InitialPhase (w.next pt).phase := by
  unfold MemberAt.next
  split
  · split <;> exact h
  · exact show InitialPhase memberReturnPhase from by unfold InitialPhase; decide

variable {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
  {j : Nat} {st child : Strand SourcePt} {g f : Frame SourcePt} {es : Launch.Entries SourcePt}
  {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey}

private theorem launchPhase (formed : SitesFormed code.code)
    (batch : SourceBatch code (ms j) (ms (j+1)) st g es cs q)
    (e : SourcePt × List (String × Held)) (mem : e ∈ es) : InitialPhase e.1.phase := by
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
      exact show InitialPhase 0 from by unfold InitialPhase; decide
    · rw [entry]
      exact nextPhase _ _ (show InitialPhase 0 from by unfold InitialPhase; decide)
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
          exact nextPhase _ _ phase

private theorem plain (c : SiteCode) (pt : SourcePt) (act : ActId) (h : InitialPhase pt.phase) :
    RowFinishes AtomicEnds.Stays (c.plainRow pt act) := by
  refine c.plainRow_finishes pt act ?_ (fun _ => True.intro) (fun _ _ _ _ => True.intro)
  rcases AtomicEnds.sourceRow_ends (fun q _ => q) c.base.params c.base.source posInfo pt act with ok | ⟨bad, _⟩
  · exact ok
  · exact (bad.elim h.1 h.2).elim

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
    · exact (bad.elim h.1 h.2).elim

theorem Edge.firstControl {Q : Type} {J : Judges Q} {views : SourcePt → SiteView Q}
    {m u b : Machine SourcePt} {s : StrandId}
    (edge : Edge code env J views m u b s y k)
    (formed : SitesFormed code.code)
    (lookup : b.strand? y = some child) (frames : child.frames = [f])
    {ctl : Control SourcePt} {t : Store} {events : List RowEvent}
    (path : RowPrefix child.reach (Code.rowAt code f.point f.act) b.store (.finish ctl) t events) :
    ctl.isTail = false ∧ ∀ next, ctl ≠ .atomicEnd next := by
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
  have phase := launchPhase formed batch _ (List.getElem_mem L.index)
  rw [eq] at phase
  obtain ⟨_, _, _, _, _, _, launches⟩ := L.site
  have own : f.point.OfMember := by
    rw [← eq]
    exact (own_execRow_finishes st.reach ((siteCode_rowsKeepFirst code.code).begins g.point g.act)
      launches) _ (List.getElem_mem L.index)
  have ran : execRow child.reach (Code.rowAt code.code f.point f.act) (ms (j+1)).store [] =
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

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.Edge.noInput

#print axioms Kernel.MemberEntry.Edge.firstControl
