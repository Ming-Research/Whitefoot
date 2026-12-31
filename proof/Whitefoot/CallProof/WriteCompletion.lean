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

/-! # A member leaves its region once [PAR-2, GIVE-1]

The transfer out of a member's region goes to the member's return
(`MemberAt.next`), whose row only hands references back. A completed
external declaration is therefore not reached again by the same member.
This follows the member's own frames and assumes nothing about how often
a statement runs. -/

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

/-- The member's strand is about to return or has returned. A strand
waiting for a call or a nested site is neither. -/
def Completed (w : MemberAt) (x : Strand SourcePt) : Prop :=
  x.mode = .run ∧ (x.frames = [] ∨ ∃ f, x.frames = [f] ∧ f.point = memberEndPoint w)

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

private theorem completed_ends (has : c.code.hasMember w = true) {fs rest : List (Frame SourcePt)}
    {f : Frame SourcePt} {ctl : Control SourcePt}
    (stack : fs = [] ∨ ∃ f, fs = [f] ∧ f.point = memberEndPoint w)
    (eq : fs = f :: rest) (ends : Ends c f ctl) : ctl = .ret [] ∧ rest = [] := by
  subst eq
  rcases stack with none_ | ⟨g, one, here⟩
  · cases none_
  · cases one
    exact ⟨end_row has here ends, rfl⟩

private theorem frames_move (has : c.code.hasMember w = true) {new : ActId → Prop}
    {fs gs : List (Frame SourcePt)} {md md' : Mode SourcePt} (run : md = .run)
    (stack : fs = [] ∨ ∃ f, fs = [f] ∧ f.point = memberEndPoint w)
    (move : Move c new fs md gs md') :
    md' = .run ∧ (gs = [] ∨ ∃ f, gs = [f] ∧ f.point = memberEndPoint w) := by
  subst run
  cases move with
  | still goes _ _ =>
    refine ⟨?_, stack⟩
    cases md' with
    | run => rfl
    | _ => simp [next?] at goes
  | leave goes => simp [next?] at goes
  | leaveNone => exact ⟨rfl, .inl rfl⟩
  | next ends mem =>
    obtain ⟨rfl, _⟩ := completed_ends has stack rfl ends
    simp [Control.continuations] at mem
  | enter ends mem _ _ _ _ =>
    obtain ⟨rfl, _⟩ := completed_ends has stack rfl ends
    simp [Control.continuations] at mem
  | call ends _ => cases (completed_ends has stack rfl ends).1
  | inOrder ends _ => cases (completed_ends has stack rfl ends).1
  | ret ends => exact ⟨rfl, .inl (completed_ends has stack rfl ends).2⟩
  | tail ends _ => cases (completed_ends has stack rfl ends).1

theorem completed_move (has : c.code.hasMember w = true) {new : ActId → Prop} {x X : Strand SourcePt}
    (old : Completed w x) (move : Move c new x.frames x.mode X.frames X.mode) : Completed w X :=
  frames_move has old.1 old.2 move

theorem completed_step (has : c.code.hasMember w = true) {m n : Machine SourcePt} {src : StepSource}
    (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    {z : Strand SourcePt} (before : m.strand? y = some z) (old : Completed w z) :
    ∃ x, n.strand? y = some x ∧ Completed w x := by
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
      obtain ⟨_, _, _, _, s, rfl, look⟩ := opened
      obtain rfl := Option.some.inj (look.symm.trans before)
      rcases why with ⟨_, _, _, _, _, ends, _⟩ | ⟨_, _, _, ends, _⟩ <;>
        cases (completed_ends has old.2 frames ends).1
  · obtain ⟨x', found, _⟩ := Owing.strand_kept reach step before
    rcases mv.each y x' who found with same | ⟨absent, _⟩
    · obtain rfl := Option.some.inj (same.symm.trans before)
      exact ⟨_, found, old⟩
    · rw [absent] at before
      cases before

/-- The turn in which the member leaves its region. -/
structure Completes (ms : Nat → Machine SourcePt) (w : MemberAt) (y : StrandId) (i : Nat) : Prop where
  before : ∃ z, (ms i).strand? y = some z ∧ ¬ Completed w z
  after : ∃ z, (ms (i + 1)).strand? y = some z ∧ Completed w z

theorem completed_along {ms : Nat → Machine SourcePt} {p i t : Nat} (run : RunTo c env ms p)
    (has : c.code.hasMember w = true) (first : Completes ms w y i) (after : i < t) (le : t ≤ p) :
    ∃ z, (ms t).strand? y = some z ∧ Completed w z := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases now : i = t
    · exact now ▸ first.after
    obtain ⟨z, look, done⟩ := ih (by omega) (by omega)
    obtain ⟨src, step⟩ := run.2 t (by omega)
    exact completed_step has (run.started (by omega)) step look done

/-- No later turn leaves the region again. In particular an external
declaration completed in turn `i` has no second installation by the
member, whichever strands ran in between. -/
theorem Completes.once {ms : Nat → Machine SourcePt} {p i t : Nat} (run : RunTo c env ms p)
    (has : c.code.hasMember w = true) (first : Completes ms w y i) (after : i < t) (le : t ≤ p) :
    ¬ Completes ms w y t := by
  intro again
  obtain ⟨z, look, done⟩ := completed_along run has first after le
  obtain ⟨z', look', other⟩ := again.before
  cases Option.some.inj (look.symm.trans look')
  exact other done

/-- A row of the member which goes to a statement outside the region
completes it. The successor comes from the control that ran. -/
theorem goto_completes {ms : Nat → Machine SourcePt} {i : Nat} {x : Strand SourcePt}
    {f : Frame SourcePt} {store : Store} {evs : List RowEvent} {q : SourcePt}
    (step : stepBy c env (ms i) y = some (ms (i + 1))) (look : (ms i).strand? y = some x)
    (ran : StepUses.Ran c (ms i) x f [] store evs (.goto (w.next q)))
    (inside : f.point ≠ memberEndPoint w) (outside : w.region.isPrefixOf q.pos = false) :
    Completes ms w y i := by
  refine ⟨⟨x, look, ?_⟩, ?_⟩
  · rintro ⟨_, none_ | ⟨g, one, here⟩⟩
    · rw [ran.frames] at none_
      cases none_
    · rw [ran.frames] at one
      cases one
      exact inside here
  obtain ⟨u, es, control, done⟩ :=
    ReplaySteps.rowNextOf step look ran.owes ran.mode ran.frames ran.row
  have kept : (ms (i + 1)).strand? y = u.strand? y := by
    rw [done]
    rfl
  suffices now : u.strand? y =
      some { x with steps := x.steps + 1, frames := [{ f with point := w.next q }] } from
    ⟨_, kept.trans now, ran.mode, .inr ⟨_, rfl, next_outside outside⟩⟩
  simp only [applyControl] at control
  cases control
  have id : x.id = y := ReplaySteps.foundId look
  exact FrameStep.strand?_setStrand_self _ (y := x) id
    ((StrandOrigins.strand?_same (ReplaySteps.rowMachine_strands _ _ _ _) y).trans look)

/-- The return of a callee whose caller resumes at the member's end
completes it. The caller's point is the one its call saved, so a `let`
whose value a function returns is completed by that return. -/
theorem return_completes {ms : Nat → Machine SourcePt} {i : Nat} {x : Strand SourcePt}
    {h f : Frame SourcePt} {store : Store} {evs : List RowEvent} {vs : List Owned}
    (step : stepBy c env (ms i) y = some (ms (i + 1))) (look : (ms i).strand? y = some x)
    (ran : StepUses.Ran c (ms i) x h [f] store evs (.ret vs)) (resumes : f.point = memberEndPoint w) :
    Completes ms w y i := by
  refine ⟨⟨x, look, ?_⟩, ?_⟩
  · rintro ⟨_, none_ | ⟨g, one, _⟩⟩
    · rw [ran.frames] at none_
      cases none_
    · rw [ran.frames] at one
      cases one
  obtain ⟨u, es, control, done⟩ :=
    ReplaySteps.rowNextOf step look ran.owes ran.mode ran.frames ran.row
  have kept : (ms (i + 1)).strand? y = u.strand? y := by
    rw [done]
    rfl
  suffices now : u.strand? y = some { x with steps := x.steps + 1, frames := [f] } from
    ⟨_, kept.trans now, ran.mode, .inr ⟨f, rfl, resumes⟩⟩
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
         ReplaySteps.rowMachine_strands])

#print axioms Completes.once
#print axioms goto_completes
#print axioms return_completes

end Kernel.CallProof
