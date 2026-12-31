module

public import Whitefoot.DescribeProof.LoopHeader
public import Whitefoot.DescribeProof.MemberPreparation
public import Whitefoot.DescribeProof.MemberRunTurn
public import Whitefoot.DescribeProof.MemberRunLower
public import Whitefoot.OwnProofs.ExitControlSame
public import Whitefoot.OwnProofs.ExitOthers

/-!
# A row between two statements supplies no reference

At the edge out of a run and after the iterations of a loop, the frame that
reached the site takes a row of its own. The row writes no reference and
puts no frame on the stack.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open ReadyArrivalsProof

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt} {s : StrandId}
  {k : Frame SourcePt}

private theorem betweenBody {c : SiteCode} {pt : SourcePt} (formed : SitesFormed c)
    (plain : pt.caller = none) (on : c.between pt = true) :
    (∃ fn, c.base.source.fn? pt.fn = some fn) ∧
      ((pt.phase = runLeavePhase ∧ c.inRun pt.fn pt.pos = true) ∨
        (pt.phase = loopLaunchPhase ∧ c.isLoop pt.fn pt.pos = true)) := by
  simp only [SiteCode.between, plain, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at on
  refine ⟨?_, on⟩
  rcases on with ⟨_, site⟩ | ⟨_, site⟩
  · obtain ⟨x, hx, at_⟩ := List.any_eq_true.mp site
    simp only [Bool.and_eq_true, beq_iff_eq] at at_
    obtain ⟨fn, body, _⟩ := formed x hx
    exact ⟨fn, at_.1.1 ▸ body⟩
  · obtain ⟨x, hx, at_⟩ := List.any_eq_true.mp site
    simp only [Bool.and_eq_true, beq_iff_eq] at at_
    obtain ⟨fn, body, _⟩ := formed x hx
    exact ⟨fn, at_.1.1 ▸ body⟩

private theorem betweenRow (formed : SitesFormed b.code) (plain : k.point.caller = none)
    (on : b.code.between k.point = true) {r : StrandReach} (straight : r.redirect = [])
    {t u : Store} {acc events : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow r (Code.rowAt b k.point k.act) t acc = .ok u events ctl) :
    (∀ q v, u.root? q = some v → v.places ≠ [] → t.root? q = some v) ∧
      ∃ next, ctl = .goto next ∨ ∃ ends rel, ctl = .scopeExit ends rel next := by
  obtain ⟨⟨fn, body⟩, ⟨phase, site⟩ | ⟨phase, site⟩⟩ := betweenBody formed plain on
  · have absent : b.code.siteAt k.point = none := by
      apply List.find?_eq_none.mpr
      intro s _
      cases s.form <;> simp [plain, phase, runLeavePhase]
    have row : (Code.rowAt b k.point k.act : Row SourcePt) =
        edge (fun q _ => q) b.code.base.params posInfo fn k.act k.point.pos 0 []
          (followingWith fn.body k.point.pos) := by
      change b.code.rowAt k.point k.act = _
      simp [SiteCode.rowAt, absent, plain, SiteCode.plainRow, body, phase, site, runLeavePhase, loopLaunchPhase]
    rw [row] at ran
    unfold edge at ran
    split at ran
    · cases ran
    dsimp only at ran
    split at ran
    · simp only [execRow] at ran
      cases ran
      exact ⟨fun _ _ h _ => h, _, .inl rfl⟩
    · simp only [execRow] at ran
      cases ran
      exact ⟨fun _ _ h _ => h, _, .inr ⟨_, _, rfl⟩⟩
  · have row := (Loop.atHeader (b := b) (g := k) (.inl plain) (.inr phase) body site).2
    have two : k.point.phase ≠ 2 := by rw [phase]; decide
    have inside : k.point.inside = none := by simp only [SourcePt.inside, plain]
    rw [row, ite_eq_right two, inside] at ran
    change execRow r (loopEndRow fn (Loop.localPoint k.point) k.act) t acc = _ at ran
    unfold loopEndRow at ran
    split at ran
    · cases ran
    rename_i pi info
    obtain ⟨v, _, _, ran⟩ := Loop.read_ok ran
    split at ran
    · rename_i upper _
      simp only [execRow, straight] at ran
      split at ran
      · rename_i store _ put
        change some (t.setRoot (.binding k.act _) (some (.owned (.int 64 false upper)))) = some store at put
        cases put
        cases ran
        refine ⟨fun q v get has => ?_, _, .inl rfl⟩
        by_cases same : q = .binding k.act (loopBinder pi.stmt (Loop.localPoint k.point).pos)
        · subst q
          rw [Store.root?_setRoot_self] at get
          cases get
          exact absurd rfl has
        · rw [Store.root?_setRoot_other _ _ same] at get
          exact get
      · cases ran
    · cases ran

/-- A strand that is ready executes its next step itself. -/
theorem readyStep {src : StepSource} (ready : Ready m s k) (step : stepAt b env m src = some u)
    (own : src.concerns = s) (live : u.ended = none) : stepBy b env m s = some u := by
  obtain ⟨_, x, hx, _, _, mode, _⟩ := ready
  cases src with
  | strand t =>
    have same : t = s := own
    subst t
    exact step
  | host t =>
    have same : t = s := own
    subst t
    obtain ⟨y, _, _, _, _, _, _, hy, _, waiting, _⟩ := Strands.stepAt_host step
    cases hx.symm.trans hy
    rw [mode] at waiting
    cases waiting
  | terminate =>
    have ended := terminate_ended step
    rw [live] at ended
    cases ended

theorem betweenTurn {src : StepSource} (formed : SitesFormed b.code) (h : Located b.code m)
    (ready : Ready m s k) (plain : k.point.caller = none) (on : b.code.between k.point = true)
    (step : stepAt b env m src = some u) (own : src.concerns = s) (live : u.ended = none) :
    (∀ q v, u.store.root? q = some v → v.places ≠ [] → m.store.root? q = some v) ∧
      ∃ x y, m.strand? s = some x ∧ u.strand? s = some y ∧ stackActs y = stackActs x := by
  have turn := readyStep ready step own live
  obtain ⟨open_, x, found, going, pending, mode, fs, frames⟩ := ready
  obtain ⟨n, eff, raw, rfl⟩ := ConsumeKeeps.stepBy_commit turn
  obtain ⟨_, _, room⟩ := stepStrand_next_shape raw
  rw [stepStrand_row open_ found going room pending mode] at raw
  unfold rowStep at raw
  rw [show ({ x with steps := x.steps + 1 } : Strand SourcePt).reach = x.reach from rfl] at raw
  simp only [frames] at raw
  split at raw
  · cases raw
  rename_i store events ctl ran
  obtain ⟨kept, next, shape⟩ := betweenRow formed plain on (h.straight x (List.mem_of_find?_eq_some found)) ran
  have after := Machine.afterRow_store m x.id store events
  have look : (m.afterRow x.id store events).strand? s = some x := by
    unfold Machine.strand?
    rw [Machine.afterRow_strands]
    exact found
  have sid := StepWalk.found_id found
  have same : ∀ y : Strand SourcePt, y.frames = {k with point := next} :: fs → stackActs y = stackActs x := by
    intro y top
    simp only [stackActs, FrameReach.keys, top, frames, List.map_cons, FrameReach.key]
  rcases shape with rfl | ⟨ends, rel, rfl⟩
  · have stored : n.store = store := (ControlSame.goto_store raw).trans after
    refine ⟨fun q v get => kept q v (stored ▸ get), x, ?_⟩
    simp only [applyControl] at raw
    injection raw with raw _
    subst raw
    exact ⟨_, found, FrameStep.strand?_setStrand_self _ (y := x) sid look, same _ rfl⟩
  · have stored : n.store = store := (ControlSame.scopeExit_store raw).trans after
    refine ⟨fun q v get => kept q v (stored ▸ get), x, ?_⟩
    simp only [applyControl] at raw
    split at raw
    · injection raw with raw _
      subst raw
      refine ⟨_, found, FrameStep.strand?_setStrand_self _ (y := x) sid ?_, same _ rfl⟩
      split
      · exact look
      · exact (ExitOthers.emit_strand? _ _ _ _).trans look
    · cases raw

#print axioms betweenTurn

end Kernel.DescribeProof.MemberStacks
