module

public import Whitefoot.DescribeProof.MemberPreparation
public import Whitefoot.DescribeProof.Others
public import Whitefoot.CallProof.Beginnings
public import Whitefoot.CallProof.SavedFailure
public import Whitefoot.ConcurrencyProof.MemberRestrict
public import Whitefoot.SourceRowsProof

/-!
# Saved reference values while another strand steps

The activation that owns a slot need not have the strand's id. Locate
its frame, then exclude overlapping writes by the other strand. Stop at the
launch: an unused sibling copy need not follow a later hand-back.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open MemberInputs ReadyArrivalsProof

variable {b : Started SiteCode} {env : Env}
  {m u : Machine SourcePt} {s : StrandId} {x : Strand SourcePt} {g : Frame SourcePt}
  {refs : List (String × Held)} {src : StepSource} {fs : Frames}

theorem otherBinding {f : Frame SourcePt} (reach : Reaches b env (Machine.start b) m)
    (rows : RowsStayLocalIn b env u) (step : stepAt b env m src = some u)
    (live : u.ended = none) (found : m.strand? s = some x) (ne : src.concerns ≠ s)
    (hf : f ∈ x.frames)
    (joins : ∀ i w, m.strand? i = some w → w.member = true → x.mode.joins i = false)
    (n : String) : u.store.root? (.binding f.act n) = m.store.root? (.binding f.act n) := by
  have active : src ≠ .terminate := by
    intro eq
    subst src
    have ended := terminate_ended step
    rw [live] at ended
    cases ended
  have before := MemberRestriction.localRows (.step _ _ _ src step (.refl _)) rows
  have apart := CallProof.otherAccessesApart (q := Place.binding f.act n) (name := n)
    rfl reach step active ne found hf joins
    (siteCode_startArgsAreValues b.code) before rows
  change u.store.get? (Place.binding f.act n) = m.store.get? (Place.binding f.act n)
  apply Classical.byContradiction
  intro diff
  rcases frameWrites _ _ b env m u src _ reach step diff with
    ⟨e, he, a, kind, _, overlap⟩ | ⟨a, name, root, changed⟩
  · have missed := List.all_eq_true.mp apart.1 e he
    simp only [kind, overlap, Bool.not_true, Bool.false_eq_true] at missed
  · obtain ⟨rfl, rfl⟩ := Root.binding.inj root
    exact changed apart.2

theorem savedStep (h : Located b.code m)
    (reach : Reaches b env (Machine.start b) m) (rows : RowsStayLocalIn b env u)
    (step : stepAt b env m src = some u) (live : u.ended = none)
    (found : m.strand? s = some x) (same : u.strand? s = some x) (mode : x.mode = .run)
    (head : x.frames = g :: fs) (saved : SavedRefs m.store (homeIn g.point.inside g.act) refs) :
    SavedRefs u.store (homeIn g.point.inside g.act) refs := by
  have hx : x ∈ m.strands := List.mem_of_find?_eq_some found
  have other := Others.source_other (StrandSteps.steady reach) step live found (same.trans found.symm)
  have active : src ≠ .terminate := by
    intro eq
    subst src
    have ended := terminate_ended step
    rw [live] at ended
    cases ended
  have ne : src.concerns ≠ s := by
    intro eq
    cases src with
    | strand i => exact other.1 (congrArg StepSource.strand eq)
    | host i => exact other.2 (congrArg StepSource.host eq)
    | terminate => exact active rfl
  apply saved.kept
  intro n _
  obtain ⟨f, hf, act, _⟩ := (locations (h.stack x hx)
    (f := g) (by rw [head]; exact List.mem_cons_self)).2 n
  rw [← act]
  exact otherBinding reach rows step live found ne hf (by intro i w _ _; rw [mode]; rfl) n

variable {ms : Nat → Machine SourcePt} {i j : Nat}

/-- A prepared strand remains runnable while other sources take steps. -/
def Waiting (b : Started SiteCode) (env : Env) (ms : Nat → Machine SourcePt)
    (i j : Nat) (s : StrandId) : Prop :=
  ∀ k, i ≤ k → k < j →
    (ms (k+1)).strand? s = (ms k).strand? s ∧ Located b.code (ms k) ∧
    RowsStayLocalIn b env (ms (k+1)) ∧
    ∀ x, (ms k).strand? s = some x → x.mode = .run

theorem savedAtLaunch (run : RunTo b env ms j) (le : i ≤ j)
    (live : (ms j).ended = none) (waits : Waiting b env ms i j s)
    (found : (ms i).strand? s = some x) (head : x.frames = g :: fs)
    (saved : SavedRefs (ms i).store (homeIn g.point.inside g.act) refs) :
    (ms j).strand? s = some x ∧ SavedRefs (ms j).store (homeIn g.point.inside g.act) refs := by
  induction le with
  | refl => exact ⟨found, saved⟩
  | @step k le ih =>
    obtain ⟨src, step⟩ := run.2 k (Nat.lt_succ_self _)
    obtain ⟨here, prior⟩ := ih (run.before (Nat.le_succ k)) (running_of_stepAt step)
      (fun l hi lt => waits l hi (Nat.lt_succ_of_lt lt))
    obtain ⟨same, h, rows, mode⟩ := waits k le (Nat.lt_succ_self _)
    exact ⟨same.trans here, savedStep h (run.started (Nat.le_succ k)) rows step
      live here (same.trans here) (mode x here) head prior⟩

/-- Retain the actual unfiltered preparation arguments through the
waiting interval. Their source names belong to the preparation store.
Only the physical values are compared again at launch. -/
theorem runPrepared (run : RunTo b env ms j) (lt : i < j)
    (live : (ms j).ended = none) (waits : Waiting b env ms (i+1) j s)
    (h : Located b.code (ms i)) (ready : Ready (ms i) s g) (found : (ms i).strand? s = some x)
    {site : SourceSite} {fn : SourceFn} (at_ : b.code.siteAt g.point = some site)
    (form : site.form = .run) (fn_ : b.code.base.source.fn? site.fn = some fn)
    (reads : site.ready fn g.point = false) (step : stepBy b env (ms i) s = some (ms (i+1))) :
    (∀ n, viewNames (ms i).running (.binding (homeIn g.point.inside g.act n) n) =
      .binding g.readAct n) ∧ x.reach.redirect = [] ∧
    (∀ r, (ms i).store.rootExists (viewNames (ms i).running r) = (ms i).store.rootExists r) ∧
    ∃ args : Launch.Args, args.map Prod.fst = usedRefs fn site.positions ∧
      (∀ arg ∈ args, (ms i).store.acts.contains (homeIn g.point.inside g.act arg.1) = true ∧
        (ms i).store.root? (.binding (homeIn g.point.inside g.act arg.1) arg.1) = some arg.2) ∧
      ∃ y tail, (ms j).strand? s = some y ∧
        y.frames = {g with point := {g.point with caller := some (.launch none args g.point.inside)}} :: tail ∧
        SavedRefs (ms j).store (homeIn g.point.inside g.act) args := by
  obtain ⟨store, _, args, y, tail, after, head, names, saved⟩ :=
    preparation h ready found at_ form fn_ reads step
  obtain ⟨here, now⟩ := savedAtLaunch run lt live waits after head (refs := args) saved
  obtain ⟨_, z, lookup, _, _, _, fs, frames⟩ := ready
  have same := Option.some.inj (found.symm.trans lookup)
  subst z
  have mem := List.mem_of_find?_eq_some found
  have act : g.readAct = reaching g.point.inside g.act := by
    change g.point.callAct?.getD (reaching g.point.inside g.act) = _
    rw [(RunLaunches.site_point at_ form).2.2.2.2]
    rfl
  refine ⟨by rw [act]; exact h.topHome mem frames, h.straight x mem, h.live,
    args, names, ?_, y, tail, here, head, now⟩
  rw [store] at saved
  intro arg member
  have get := saved arg member
  exact ⟨List.contains_iff_mem.mpr (h.inv.inv.bound (homeIn g.point.inside g.act arg.1) arg.1 (by rw [get]; rfl)), get⟩

theorem runCopies (run : RunTo b env ms j) (lt : i < j)
    (live : (ms j).ended = none) (waits : Waiting b env ms (i+1) j s)
    (h : Located b.code (ms i)) (ready : Ready (ms i) s g) (found : (ms i).strand? s = some x)
    {site : SourceSite} {fn : SourceFn} (at_ : b.code.siteAt g.point = some site)
    (form : site.form = .run) (fn_ : b.code.base.source.fn? site.fn = some fn)
    (reads : site.ready fn g.point = false) (step : stepBy b env (ms i) s = some (ms (i+1))) :
    ∃ y f fs, (ms j).strand? s = some y ∧ y.frames = f :: fs ∧
      SavedRefs (ms j).store (homeIn f.point.inside f.act) f.point.refs := by
  obtain ⟨_, _, _, args, _, _, y, tail, here, head, now⟩ :=
    runPrepared run lt live waits h ready found at_ form fn_ reads step
  exact ⟨y, _, tail, here, head, now.launch g.point none g.point.inside⟩

/-- Both the special outer call and the ordinary statement receive the
same suffix. Only the used subset of that suffix belongs to `given`. -/
theorem runArguments {prm : RowParams} {source : Source} {site : SourceSite} {fn : SourceFn}
    {atPos : SPos} {e : SourcePt × List (String × Held)}
    (made : siteMember prm source site fn g.point.inside g.act g.point.refs atPos = .ok e)
    (saved : SavedRefs m.store (homeIn g.point.inside g.act) g.point.refs) :
    ∃ privateArgs, e.2 = privateArgs ++ g.point.refs ∧
      ∀ x ∈ g.point.refs, m.store.root? (.binding (homeIn g.point.inside g.act x.1) x.1) = some x.2 := by
  unfold siteMember at made
  repeat' split at made
  all_goals first | (cases made; done) | (cases made; exact ⟨_, rfl, saved⟩)

#print axioms savedStep
#print axioms savedAtLaunch
#print axioms runPrepared
#print axioms runCopies
#print axioms runArguments

end Kernel.DescribeProof.MemberStacks
