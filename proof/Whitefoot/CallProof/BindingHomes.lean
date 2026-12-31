module

public import Whitefoot.CallProof.FrameHomes
public import Whitefoot.CallProof.Members

/-! # A name's owner relative to a particular launch [PAR-1, REF-1] -/

@[expose] public section


namespace Kernel.CallProof

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

variable {T K C P : Type} [FrameNaming P] [Code C P] {prog : Prog T K} {r : Realization T P} {c : C} {env : Env}
  {ms : Nat → Machine P} {p : Nat} {x : String} {owner : ActId} {h : Frame P}

/-- At the edge that began the compared member, the owner was
already allocated. A binder created inside that member instead
takes the private branch, even if a deeper launch inherits it. -/
theorem NameHome.classify (path : NameHome prog r c env ms p x owner h) (run : RunTo c env ms p)
    {j : Nat} {s : StrandId} {st : Strand P} {g : Frame P} {a : ActId}
    (start : BeginsAt c env (ms j) s st g (ms (j + 1)) a) (lt : j < p)
    (under : BegunFrom c env ms p a h.act) :
    BegunFrom c env ms p a owner ∨
      (LaunchOnly prog r c env ms p a h.act ∧ g.home x = owner ∧ FrameStep.Allocated (ms j) owner) := by
  induction path with
  | localAt eq _ => exact .inl (eq.symm ▸ under)
  | member previous edge early node none_ _ ih =>
    rcases begun_pred run under edge early with eq | before
    · subst a
      obtain ⟨rfl, _, rfl⟩ := begins_once run start lt edge early
      have le := Nat.le_of_lt early
      exact .inr ⟨.self, previous.lookup, begun_allocated (run.before le)
        (begun_at run le previous.descends (running_allocated edge.running)) (running_allocated edge.running)⟩
    · rcases ih before with local_ | ⟨chain, home, old⟩
      · exact .inl local_
      · exact .inr ⟨.step chain edge early node none_, home, old⟩

#print axioms NameHome.classify

end Kernel.CallProof
