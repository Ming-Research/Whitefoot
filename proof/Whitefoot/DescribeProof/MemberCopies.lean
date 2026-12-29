import Whitefoot.DescribeProof.MemberPreparation
import Whitefoot.DescribeProof.Others
import Whitefoot.CallProof.Beginnings

/-!
# Saved reference values while another strand steps

The activation that owns a slot need not have the strand's id. Locate
its frame, then use the ownership order of this very prefix. Stop at the
launch: an unused sibling copy need not follow a later hand-back.
-/

namespace Kernel.DescribeProof.MemberStacks

open MemberInputs ReadyArrivalsProof

variable {Ty : Type} [DecidableEq Ty] {R : SeqRun (Started SiteCode) SourcePt Ty}
  {m u : Machine SourcePt} {s : StrandId} {x : Strand SourcePt} {g : Frame SourcePt}
  {refs : List (String × Held)} {src : StepSource} {fs : Frames}

theorem savedStep (h : Located R.code.code m)
    (reach : R.Reached m) (run : R.AgreedRun m) (edge : R.Edge m src u) (goes : R.Goes m src u)
    (step : stepAt R.code R.env m src = some u) (live : u.ended = none)
    (found : m.strand? s = some x) (same : u.strand? s = some x) (head : x.frames = g :: fs)
    (saved : Saved m.store (homeIn g.point.inside g.act) refs) :
    Saved u.store (homeIn g.point.inside g.act) refs := by
  have hx : x ∈ m.strands := List.mem_of_find?_eq_some found
  have kept := Others.unread_kept reach run edge goes live found (same.trans found.symm)
    (by rw [head]; simp)
  apply saved.kept
  intro n _
  obtain ⟨f, hf, act, _⟩ := (locations (h.stack x hx)
    (f := g) (by rw [head]; exact List.mem_cons_self)).2 n
  apply kept.root
  change R.order.home (homeIn g.point.inside g.act n).1 = s
  rw [← act]
  exact (ExitHistory.frame_ids reach (running_of_stepAt step) hx f hf).trans (StepWalk.found_id found)

variable {ms : Nat → Machine SourcePt} {i j : Nat}

/-- The ownership evidence belongs only to the intervening edges. There is
no premise about the launching row's answers or its successor. -/
def Waiting (R : SeqRun (Started SiteCode) SourcePt Ty) (ms : Nat → Machine SourcePt)
    (i j : Nat) (s : StrandId) : Prop :=
  ∀ k, i ≤ k → k < j →
    (ms (k+1)).strand? s = (ms k).strand? s ∧ Located R.code.code (ms k) ∧
    R.Reached (ms k) ∧ R.AgreedRun (ms k) ∧
    ∀ src, stepAt R.code R.env (ms k) src = some (ms (k+1)) →
      R.Edge (ms k) src (ms (k+1)) ∧ R.Goes (ms k) src (ms (k+1))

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
    obtain ⟨same, h, reach, agree, atStep⟩ := waits k le (Nat.lt_succ_self _)
    obtain ⟨edge, goes⟩ := atStep src step
    exact ⟨same.trans here, savedStep h reach agree edge goes step live here (same.trans here) head prior⟩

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
