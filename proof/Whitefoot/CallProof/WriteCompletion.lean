module

public import Whitefoot.CallProof.FrameMoves
public import Whitefoot.CallProof.Launches
public import Whitefoot.ConcurrencyProof.JoinsOwed
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.ConcurrencyProof.StepUses
public import Whitefoot.ConcurrencyProof.StrandTrace
public import Whitefoot.MemberRowsProof
public import Whitefoot.OwnProofs.Common
public import Whitefoot.OwnProofs.Store
public import Whitefoot.SourceSites

/-! # A member installs an external binding once [PAR-2, GIVE-1]

A transfer out of a member's region goes to the member's return
(`MemberAt.next`), whose row only hands references back. A call whose
statement ends a block resumes first at that statement, at the phase
whose row only ends the block's scopes and leaves (`stmtContinuation`).
From either point the member installs nothing more. An external
declaration completed there is therefore not reached again by the same
member. This follows the member's own frames and assumes nothing about
how often a statement runs. -/

@[expose] public section


namespace Kernel.CallProof

/-- The point at which a member returns to its site. -/
def memberEndPoint (w : MemberAt) : SourcePt :=
  { fn := w.fn, pos := w.region, phase := memberReturnPhase, caller := some (.member w) }

theorem next_outside {w : MemberAt} {q : SourcePt} (outside : w.region.isPrefixOf q.pos = false) :
    w.next q = memberEndPoint w := by
  unfold MemberAt.next
  rw [outside]
  rfl

/-- The control only transfers to the member's return. -/
def Leaving (w : MemberAt) (ctl : Control SourcePt) : Prop :=
  ctl = .goto (memberEndPoint w) ∨ ∃ ends rel, ctl = .scopeExit ends rel (memberEndPoint w)

/-- The row at the point does nothing but leave the member. -/
def ExitPoint (c : Started SiteCode) (w : MemberAt) (q : SourcePt) (a : ActId) : Prop :=
  ∃ ctl, Code.rowAt c q a = .finish ctl ∧ Leaving w ctl

/-- The frame stands where the member has nothing left to run. -/
def AtExit (c : Started SiteCode) (w : MemberAt) (f : Frame SourcePt) : Prop :=
  f.point = memberEndPoint w ∨ ExitPoint c w f.point f.act

/-- The member's strand is about to leave or return, or has returned. A
strand with a callee above the member's frame, or at a nested site that
does not go on at the member's return, is neither. -/
def Settled (c : Started SiteCode) (w : MemberAt) (fs : List (Frame SourcePt)) (md : Mode SourcePt) : Prop :=
  (md = .run ∧ (fs = [] ∨ ∃ f, fs = [f] ∧ AtExit c w f)) ∨
    ((∃ ids cells, md = .joining ids cells (memberEndPoint w)) ∧ ∃ f, fs = [f])

def Completed (c : Started SiteCode) (w : MemberAt) (x : Strand SourcePt) : Prop :=
  Settled c w x.frames x.mode

variable {c : Started SiteCode} {env : Env} {w : MemberAt} {y : StrandId}

theorem end_row (has : c.code.hasMember w = true) {f : Frame SourcePt} {ctl : Control SourcePt}
    (here : f.point = memberEndPoint w) (ends : Ends c f ctl) : ctl = .ret [] := by
  obtain ⟨reach, s, s', evs, ran⟩ := ends
  have absent : c.code.siteAt (memberEndPoint w) = none := by
    apply List.find?_eq_none.mpr
    intro other _
    cases other.form <;> simp [memberEndPoint, memberReturnPhase]
  have row : Code.rowAt c f.point f.act = w.handBack f.act := by
    rw [here]
    change c.code.rowAt (memberEndPoint w) f.act = _
    rw [SiteCode.rowAt, absent]
    simp [memberEndPoint, has]
  rw [row] at ran
  exact own_execRow_finishes reach (w.handBack_finishes f.act (Q := fun ctl => ctl = .ret []) rfl) ran

/-- The row at an exit makes no access and ends with its one control. -/
theorem exit_row {q : SourcePt} {a : ActId} (exit : ExitPoint c w q a) {reach : StrandReach}
    {store store' : Store} {evs : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow reach (Code.rowAt c q a) store [] = .ok store' evs ctl) : evs = [] ∧ Leaving w ctl := by
  obtain ⟨ctl', row, leaves⟩ := exit
  rw [row] at ran
  simp only [execRow, RowResult.ok.injEq] at ran
  obtain ⟨_, silent, same⟩ := ran
  exact ⟨by simpa using silent.symm, same ▸ leaves⟩

theorem exit_ends (has : c.code.hasMember w = true) {f : Frame SourcePt} {ctl : Control SourcePt}
    (at_ : AtExit c w f) (ends : Ends c f ctl) : ctl = .ret [] ∨ Leaving w ctl := by
  rcases at_ with here | exit
  · exact .inl (end_row has here ends)
  · obtain ⟨_, _, _, _, ran⟩ := ends
    exact .inr (exit_row exit ran).2

/-- Where control of a settled member goes. -/
private theorem settled_goes (has : c.code.hasMember w = true) {f : Frame SourcePt}
    {ctl : Control SourcePt} {n : SourcePt} (at_ : AtExit c w f) (ends : Ends c f ctl)
    (mem : n ∈ ctl.continuations) : n = memberEndPoint w ∧ Leaving w ctl := by
  rcases exit_ends has at_ ends with rfl | leaves
  · simp [Control.continuations] at mem
  · refine ⟨?_, leaves⟩
    rcases leaves with rfl | ⟨_, _, rfl⟩ <;> simpa [Control.continuations] using mem

private theorem settled_move (has : c.code.hasMember w = true) {new : ActId → Prop}
    {fs gs : List (Frame SourcePt)} {md md' : Mode SourcePt} (old : Settled c w fs md)
    (move : Move c new fs md gs md') : Settled c w gs md' := by
  rcases old with ⟨run, stack⟩ | ⟨⟨ids, cells, joining⟩, g, stack⟩
  · have one : ∀ {f rest}, fs = f :: rest → AtExit c w f ∧ rest = [] := by
      intro f rest eq
      rcases stack with none_ | ⟨g, one, at_⟩
      · rw [none_] at eq
        cases eq
      · rw [one] at eq
        cases eq
        exact ⟨at_, rfl⟩
    cases move with
    | still goes _ _ =>
      refine .inl ⟨?_, stack⟩
      rw [run] at goes
      cases md' with
      | run => rfl
      | _ => simp [next?] at goes
    | leave goes =>
      rw [run] at goes
      simp [next?] at goes
    | leaveNone => exact .inl ⟨rfl, .inl rfl⟩
    | next ends mem =>
      obtain ⟨at_, rfl⟩ := one rfl
      exact .inl ⟨rfl, .inr ⟨_, rfl, .inl (settled_goes has at_ ends mem).1⟩⟩
    | enter ends mem goes host header _ =>
      obtain ⟨at_, rfl⟩ := one rfl
      obtain ⟨rfl, leaves⟩ := settled_goes has at_ ends mem
      cases md' with
      | run => simp [next?] at goes
      | joining ids cells n =>
        simp only [next?, Option.some.injEq] at goes
        subst goes
        exact .inr ⟨⟨_, _, rfl⟩, _, rfl⟩
      | host =>
        obtain ⟨_, _, _, _, _, eq⟩ := host rfl
        rcases leaves with same | ⟨_, _, same⟩ <;> cases same.symm.trans eq
      | atomic =>
        obtain ⟨_, _, eq⟩ := header _ rfl
        rcases leaves with same | ⟨_, _, same⟩ <;> cases same.symm.trans eq
    | call ends _ =>
      rcases exit_ends has (one rfl).1 ends with same | same | ⟨_, _, same⟩ <;> cases same
    | inOrder ends _ =>
      rcases exit_ends has (one rfl).1 ends with same | same | ⟨_, _, same⟩ <;> cases same
    | ret ends => exact .inl ⟨rfl, .inl (one rfl).2⟩
    | tail ends _ =>
      rcases exit_ends has (one rfl).1 ends with same | same | ⟨_, _, same⟩ <;> cases same
  · subst stack
    cases move with
    | still goes host header =>
      subst joining
      cases md' with
      | run => simp [next?] at goes
      | joining ids' cells' n =>
        simp only [next?, Option.some.injEq] at goes
        subst goes
        exact .inr ⟨⟨_, _, rfl⟩, g, rfl⟩
      | host => simp [hosting] at host
      | atomic => simp [header?] at header
    | leave goes =>
      rw [joining] at goes
      simp only [next?, Option.some.injEq] at goes
      subst goes
      exact .inl ⟨rfl, .inr ⟨_, rfl, .inl rfl⟩⟩
    | _ => cases joining

theorem completed_move (has : c.code.hasMember w = true) {new : ActId → Prop} {x X : Strand SourcePt}
    (old : Completed c w x) (move : Move c new x.frames x.mode X.frames X.mode) : Completed c w X :=
  settled_move has old move

theorem completed_step (has : c.code.hasMember w = true) {m n : Machine SourcePt} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {z : Strand SourcePt} (before : m.strand? y = some z) (old : Completed c w z) :
    ∃ x, n.strand? y = some x ∧ Completed c w x := by
  by_cases live : src = .terminate
  · subst live
    have same : n.strands = m.strands := by
      simp only [stepAt, terminateStep] at step
      repeat' split at step
      all_goals first
        | (cases step; done)
        | (cases step; rfl)
    exact ⟨z, (StrandOrigins.strand?_same same y).trans before, old⟩
  obtain ⟨x, X, mv⟩ := StrandTrace.moves reach step live
  by_cases who : y = src.concerns
  · subst who
    obtain rfl := Option.some.inj (mv.before.symm.trans before)
    refine ⟨X, mv.here, ?_⟩
    have id : X.id = src.concerns := Lineage.foundId mv.here
    have nodup := strandIds_nodup reach
    rcases step_moves step X (List.mem_of_find?_eq_some mv.here) with same | ⟨v, hv, ⟨move, _, eq⟩ | born⟩
    · have look := strand?_of_nodup nodup same
      rw [id] at look
      obtain rfl := Option.some.inj (look.symm.trans before)
      exact old
    · have look := strand?_of_nodup nodup hv
      rw [← eq, id] at look
      obtain rfl := Option.some.inj (look.symm.trans before)
      exact completed_move has old move
    · obtain ⟨_, f, rest, g, frames, _, _, opened, why⟩ := born
      obtain ⟨_, _, _, running, s, rfl, look⟩ := opened
      obtain rfl := Option.some.inj (look.symm.trans before)
      have at_ : AtExit c w f := by
        rcases old with ⟨_, none_ | ⟨h, one, at_⟩⟩ | ⟨⟨_, _, joining⟩, _⟩
        · rw [frames] at none_
          cases none_
        · rw [frames] at one
          cases one
          exact at_
        · cases running.symm.trans joining
      rcases why with ⟨_, _, _, _, _, ends, _⟩ | ⟨_, _, _, ends, _⟩ <;>
        rcases exit_ends has at_ ends with same | same | ⟨_, _, same⟩ <;> cases same
  · obtain ⟨x', found, _⟩ := Owing.strand_kept reach step before
    rcases mv.each y x' who found with same | ⟨absent, _⟩
    · obtain rfl := Option.some.inj (same.symm.trans before)
      exact ⟨_, found, old⟩
    · rw [absent] at before
      cases before

/-- The turn after which the member installs nothing more. -/
structure Completes (c : Started SiteCode) (ms : Nat → Machine SourcePt) (w : MemberAt) (y : StrandId) (i : Nat) : Prop where
  before : ∃ z, (ms i).strand? y = some z ∧ ¬ Completed c w z
  after : ∃ z, (ms (i + 1)).strand? y = some z ∧ Completed c w z

theorem completed_along {ms : Nat → Machine SourcePt} {p i t : Nat} (run : RunTo c env ms p)
    (has : c.code.hasMember w = true) (first : Completes c ms w y i) (after : i < t) (le : t ≤ p) :
    ∃ z, (ms t).strand? y = some z ∧ Completed c w z := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases now : i = t
    · exact now ▸ first.after
    obtain ⟨z, look, done⟩ := ih (by omega) (by omega)
    obtain ⟨src, step⟩ := run.2 t (by omega)
    exact completed_step has (run.started (by omega)) step look done

/-- No later turn completes the member again. In particular an external
declaration completed in turn `i` has no second installation by the
member, whichever strands ran in between. -/
theorem Completes.once {ms : Nat → Machine SourcePt} {p i t : Nat} (run : RunTo c env ms p)
    (has : c.code.hasMember w = true) (first : Completes c ms w y i) (after : i < t) (le : t ≤ p) :
    ¬ Completes c ms w y t := by
  intro again
  obtain ⟨z, look, done⟩ := completed_along run has first after le
  obtain ⟨z', look', other⟩ := again.before
  cases Option.some.inj (look.symm.trans look')
  exact other done

/-- The member that starts at `start` completes in turn `i`. A member that is
a call has no region of its own, and no turn completes it. -/
def MemberCompletes (c : Started SiteCode) (ms : Nat → Machine SourcePt) (start : SourcePt)
    (y : StrandId) (i : Nat) : Prop :=
  ∃ w, start.inside = some w ∧ c.code.hasMember w = true ∧ Completes c ms w y i

theorem MemberCompletes.once {ms : Nat → Machine SourcePt} {p i t : Nat} {start : SourcePt}
    (run : RunTo c env ms p) (first : MemberCompletes c ms start y i) (after : i < t) (le : t ≤ p) :
    ¬ MemberCompletes c ms start y t := by
  rintro ⟨w', at', _, again⟩
  obtain ⟨w, at_, has, completes⟩ := first
  cases Option.some.inj (at_.symm.trans at')
  exact completes.once run has after le again

/-- A control of the member's own row which goes on at `n` in the same turn. -/
def GoesOn (ctl : Control SourcePt) (n : SourcePt) : Prop :=
  ctl = .goto n ∨ (∃ ends rel, ctl = .scopeExit ends rel n) ∨
    (∃ kind walk v dest, ctl = .create kind walk v dest n) ∨ (∃ o dest, ctl = .share o dest n) ∨
    ∃ fn args dest writes, ctl = .host fn args false dest writes n

/-- A row that installs and goes on outside the region, or where only
the exit is left, completes the member. The row has an access of its own
or a control which makes one, so it is not the exit itself. -/
theorem row_completes {ms : Nat → Machine SourcePt} {i : Nat} {x : Strand SourcePt}
    {f : Frame SourcePt} {store : Store} {evs : List RowEvent} {ctl : Control SourcePt} {n : SourcePt}
    (step : stepBy c env (ms i) y = some (ms (i + 1))) (look : (ms i).strand? y = some x)
    (ran : StepUses.Ran c (ms i) x f [] store evs ctl) (goes : GoesOn ctl n)
    (inside : f.point ≠ memberEndPoint w) (acts : evs ≠ [] ∨ ¬ Leaving w ctl)
    (leaves : AtExit c w { f with point := n }) : Completes c ms w y i := by
  refine ⟨⟨x, look, ?_⟩, ?_⟩
  · rintro (⟨_, none_ | ⟨g, one, here | exit⟩⟩ | ⟨⟨_, _, joining⟩, _⟩)
    · rw [ran.frames] at none_
      cases none_
    · rw [ran.frames] at one
      cases one
      exact inside here
    · rw [ran.frames] at one
      cases one
      obtain ⟨silent, left⟩ := exit_row exit ran.row
      rcases acts with some_ | other
      · exact some_ silent
      · exact other left
    · cases ran.mode.symm.trans joining
  obtain ⟨stamp, windows, u, es, control, done⟩ :=
    ReplaySteps.rowNextOfWith step look ran.owes ran.mode ran.frames ran.row
  have kept : (ms (i + 1)).strand? y = u.strand? y := by
    rw [done]
    rfl
  have id : x.id = y := ReplaySteps.foundId look
  have before : ((ms i).afterStampedRow x.id store evs stamp).strand? y = some x :=
    (StrandOrigins.strand?_same (ReplaySteps.stamped_strands _ _ _ _ _) y).trans look
  suffices now : ∃ X : Strand SourcePt, u.strand? y = some X ∧ X.mode = .run ∧
      X.frames = [{ f with point := n }] by
    obtain ⟨X, at_, mode, frames⟩ := now
    exact ⟨X, kept.trans at_, .inl ⟨mode, .inr ⟨_, frames, leaves⟩⟩⟩
  rcases goes with rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · refine ⟨_, ReplaySteps.found before ?_ (Strands.goto_strands control), ran.mode, rfl⟩
    exact id
  · refine ⟨_, ReplaySteps.found before ?_ (ReplaySteps.scopeExit_exact control), ran.mode, rfl⟩
    exact id
  · refine ⟨_, ReplaySteps.found before ?_ (Strands.ctlCreate_strands control), ran.mode, rfl⟩
    exact id
  · refine ⟨_, ReplaySteps.found before ?_ (Strands.ctlShare_strands control), ran.mode, rfl⟩
    exact id
  · refine ⟨_, ReplaySteps.found before ?_ (ReplaySteps.hostNow_strands rfl control), ran.mode, rfl⟩
    exact id

/-- The return of a callee completes the member whose frame its call left
at the member's return or, where the statement ends a block, at the
phase which only ends the block's scopes. -/
theorem return_completes {ms : Nat → Machine SourcePt} {i : Nat} {x : Strand SourcePt}
    {h f : Frame SourcePt} {store : Store} {evs : List RowEvent} {vs : List Owned}
    (step : stepBy c env (ms i) y = some (ms (i + 1))) (look : (ms i).strand? y = some x)
    (ran : StepUses.Ran c (ms i) x h [f] store evs (.ret vs)) (resumes : AtExit c w f) :
    Completes c ms w y i := by
  refine ⟨⟨x, look, ?_⟩, ?_⟩
  · rintro (⟨_, none_ | ⟨g, one, _⟩⟩ | ⟨_, g, one⟩)
    · rw [ran.frames] at none_
      cases none_
    · rw [ran.frames] at one
      cases one
    · rw [ran.frames] at one
      cases one
  obtain ⟨stamp, windows, u, es, control, done⟩ :=
    ReplaySteps.rowNextOfWith step look ran.owes ran.mode ran.frames ran.row
  have kept : (ms (i + 1)).strand? y = u.strand? y := by
    rw [done]
    rfl
  suffices now : u.strand? y = some { x with steps := x.steps + 1, windows, frames := [f] } from
    ⟨_, kept.trans now, .inl ⟨ran.mode, .inr ⟨f, rfl, resumes⟩⟩⟩
  have id : x.id = y := ReplaySteps.foundId look
  simp only [applyControl, List.isEmpty_cons, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at control
  repeat' split at control
  all_goals first
    | (cases control; done)
    | (rename_i written
       cases control
       refine FrameStep.strand?_setStrand_self _ (y := x) id
         ((StrandOrigins.strand?_same ?_ y).trans look)
       rw [writePairs_strands written, Machine.dropActivation_strands, Machine.emit_strands,
         ReplaySteps.stamped_strands])

#print axioms Completes.once
#print axioms row_completes
#print axioms return_completes

end Kernel.CallProof
