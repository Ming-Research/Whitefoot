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
#print axioms runArguments

end Kernel.DescribeProof.MemberStacks
