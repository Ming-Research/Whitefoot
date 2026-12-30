import Whitefoot.DescribeProof.MemberPreparation
import Whitefoot.DescribeProof.Others
import Whitefoot.CallProof.Beginnings
import Whitefoot.CallProof.SavedFailure
import Whitefoot.ConcurrencyProof.MemberRestrict
import Whitefoot.SourceRowsProof

/-!
# Saved reference values while another strand steps

The activation that owns a slot need not have the strand's id. Locate
its frame, then exclude overlapping writes by the other strand. Stop at the
launch: an unused sibling copy need not follow a later hand-back.
-/

namespace Kernel.DescribeProof.MemberStacks

open MemberInputs ReadyArrivalsProof

variable {Ty : Type} [DecidableEq Ty] {R : SeqRun (Started SiteCode) SourcePt Ty}
  {m u : Machine SourcePt} {s : StrandId} {x : Strand SourcePt} {g : Frame SourcePt}
  {refs : List (String × Held)} {src : StepSource} {fs : Frames}

theorem savedStep {b : Started SiteCode} {env : Env} (h : Located b.code m)
    (reach : Reaches b env (Machine.start b) m) (rows : RowsStayLocalIn b env u)
    (step : stepAt b env m src = some u) (live : u.ended = none)
    (found : m.strand? s = some x) (same : u.strand? s = some x) (mode : x.mode = .run)
    (head : x.frames = g :: fs) (saved : Saved m.store (homeIn g.point.inside g.act) refs) :
    Saved u.store (homeIn g.point.inside g.act) refs := by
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
  have before := MemberRestriction.localRows (.step _ _ _ src step (.refl _)) rows
  apply saved.kept
  intro n _
  obtain ⟨f, hf, act, _⟩ := (locations (h.stack x hx)
    (f := g) (by rw [head]; exact List.mem_cons_self)).2 n
  rw [← act]
  have apart := CallProof.otherAccessesApart (q := Place.binding f.act n) (name := n)
    rfl reach step active ne found hf (by intro i w _ _; rw [mode]; rfl)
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

variable {ms : Nat → Machine SourcePt} {i j : Nat}

/-- A prepared strand remains runnable while other sources take steps. -/
def Waiting (R : SeqRun (Started SiteCode) SourcePt Ty) (ms : Nat → Machine SourcePt)
    (i j : Nat) (s : StrandId) : Prop :=
  ∀ k, i ≤ k → k < j →
    (ms (k+1)).strand? s = (ms k).strand? s ∧ Located R.code.code (ms k) ∧
    RowsStayLocalIn R.code R.env (ms (k+1)) ∧
    ∀ x, (ms k).strand? s = some x → x.mode = .run

theorem savedAtLaunch (run : RunTo R.code R.env ms j) (le : i ≤ j)
    (live : (ms j).ended = none) (waits : Waiting R ms i j s)
    (found : (ms i).strand? s = some x) (head : x.frames = g :: fs)
    (saved : Saved (ms i).store (homeIn g.point.inside g.act) refs) :
    (ms j).strand? s = some x ∧ Saved (ms j).store (homeIn g.point.inside g.act) refs := by
  induction le with
  | refl => exact ⟨found, saved⟩
  | @step k le ih =>
    obtain ⟨src, step⟩ := run.2 k (Nat.lt_succ_self _)
    obtain ⟨here, prior⟩ := ih (run.before (Nat.le_succ k)) (running_of_stepAt step)
      (fun l hi lt => waits l hi (Nat.lt_succ_of_lt lt))
    obtain ⟨same, h, rows, mode⟩ := waits k le (Nat.lt_succ_self _)
    exact ⟨same.trans here, savedStep h (run.started (Nat.le_succ k)) rows step
      live here (same.trans here) (mode x here) head prior⟩

theorem runCopies (run : RunTo R.code R.env ms j) (lt : i < j)
    (live : (ms j).ended = none) (waits : Waiting R ms (i+1) j s)
    (h : Located R.code.code (ms i)) (ready : Ready (ms i) s g) (found : (ms i).strand? s = some x)
    {site : SourceSite} {fn : SourceFn} (at_ : R.code.code.siteAt g.point = some site)
    (form : site.form = .run) (fn_ : R.code.code.base.source.fn? site.fn = some fn)
    (reads : site.ready fn g.point = false) (step : stepBy R.code R.env (ms i) s = some (ms (i+1))) :
    ∃ y f fs, (ms j).strand? s = some y ∧ y.frames = f :: fs ∧
      Saved (ms j).store (homeIn f.point.inside f.act) f.point.refs := by
  obtain ⟨_, _, values, y, tail, after, head, _, saved⟩ :=
    preparation h ready found at_ form fn_ reads step
  obtain ⟨here, now⟩ := savedAtLaunch run lt live waits after head (refs := values) saved
  exact ⟨y, _, tail, here, head, now.launch g.point none g.point.inside⟩

/-- Both the special outer call and the ordinary statement receive the
same suffix. Only the used subset of that suffix belongs to `given`. -/
theorem runArguments {prm : RowParams} {source : Source} {site : SourceSite} {fn : SourceFn}
    {atPos : SPos} {e : SourcePt × List (String × Held)}
    (made : siteMember prm source site fn g.point.inside g.act g.point.refs atPos = .ok e)
    (saved : Saved m.store (homeIn g.point.inside g.act) g.point.refs) :
    ∃ privateArgs, e.2 = privateArgs ++ g.point.refs ∧
      ∀ x ∈ g.point.refs, m.store.root? (.binding (homeIn g.point.inside g.act x.1) x.1) = some x.2 := by
  unfold siteMember at made
  repeat' split at made
  all_goals first | (cases made; done) | (cases made; exact ⟨_, rfl, saved⟩)

#print axioms savedStep
#print axioms savedAtLaunch
#print axioms runCopies
#print axioms runArguments

end Kernel.DescribeProof.MemberStacks
