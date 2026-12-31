module

public import Whitefoot.CallProof.FrameNames
public import Whitefoot.CallProof.Members

/-! # A binding's owner relative to a particular launch [PAR-1, REF-1] -/

@[expose] public section


namespace Kernel.CallProof

namespace FrameNames

private theorem seen_lookup (inside : Option MemberAt) (a : ActId) (x : String)
    (names : List String) (mem : x ∈ names) :
    (seenNames inside a names).lookup x = some (homeIn inside a x) := by
  induction names with
  | nil => cases mem
  | cons n ns ih =>
    by_cases eq : x = n
    · subst n
      simp [seenNames]
    · have tail := ih ((List.mem_cons.mp mem).resolve_left eq)
      have miss : (x == n) = false := beq_false_of_ne eq
      simpa [seenNames, List.lookup, miss] using tail

/-- A saved name uses the installed home table. This also applies
when the current reference of the same parameter has been rebound. -/
theorem inherited {g h : Frame SourcePt} {w : MemberAt} {names : List String} {x : String}
    (parent : g.point.callAct? = none) (child : h.point.callAct? = none)
    (inside : h.point.inside = some w) (seen : w.seen = seenNames g.point.inside g.act names)
    (mem : x ∈ names) (outside : w.keeps x = false) :
    (ofFrame h).home x = (ofFrame g).home x := by
  simp [ofFrame, parent, child, inside, homeIn, MemberAt.home, outside, seen,
    seen_lookup g.point.inside g.act x names mem]

theorem kept {g : Frame SourcePt} {w : MemberAt} {x : String}
    (plain : g.point.callAct? = none) (inside : g.point.inside = some w)
    (local_ : w.keeps x = true) : (ofFrame g).home x = g.act := by
  simp [ofFrame, plain, inside, homeIn, MemberAt.home, local_]

theorem wrapper {g h : Frame SourcePt} (caller : h.point.callAct? = some g.act)
    (plain : g.point.callAct? = none) (outside : g.point.inside = none) (x : String) :
    (ofFrame h).home x = (ofFrame g).home x := by
  simp [ofFrame, caller, plain, outside, homeIn]

end FrameNames

variable {T K : Type}

/-- Follow only beginnings at sites. The key stays fixed along the
route. An ordinary call can be the owner but cannot be an edge. -/
inductive BindingHome (prog : Prog T K) (r : Realization T SourcePt) (c : Started SiteCode)
    (env : Env) (ms : Nat → Machine SourcePt) (p : Nat) (x : String) (owner : ActId) :
    Frame SourcePt → Prop
  | localAt {g : Frame SourcePt} : owner = g.act → (FrameNames.ofFrame g).home x = owner →
      BindingHome prog r c env ms p x owner g
  | member {j : Nat} {st : Strand SourcePt} {g h : Frame SourcePt} {entries cells next fn i f b} :
      BindingHome prog r c env ms p x owner g →
      BeginsAt c env (ms j) st.id st g (ms (j + 1)) h.act → j < p →
      AtSite c (ms j) st g entries cells next →
      AtNode prog r g.point fn i f b → (b.node i).callSite? = none →
      (FrameNames.ofFrame h).home x = (FrameNames.ofFrame g).home x →
      BindingHome prog r c env ms p x owner h

namespace BindingHome

variable {prog : Prog T K} {r : Realization T SourcePt} {c : Started SiteCode} {env : Env}
  {ms : Nat → Machine SourcePt} {p : Nat} {x : String} {owner : ActId} {h : Frame SourcePt}

theorem lookup (path : BindingHome prog r c env ms p x owner h) :
    (FrameNames.ofFrame h).home x = owner := by
  induction path with
  | localAt _ home => exact home
  | member _ _ _ _ _ _ home ih => exact home.trans ih

theorem descends (path : BindingHome prog r c env ms p x owner h) :
    BegunFrom c env ms p owner h.act := by
  induction path with
  | localAt eq _ => rw [eq]; exact .self
  | member _ start lt _ _ _ _ ih => exact .step ih start lt

/-- At the edge that began the compared member, the owner was
already allocated. A binder created inside that member instead
takes the private branch, even if a deeper launch inherits it. -/
theorem classify (path : BindingHome prog r c env ms p x owner h) (run : RunTo c env ms p)
    {j : Nat} {s : StrandId} {st : Strand SourcePt} {g : Frame SourcePt} {a : ActId}
    (start : BeginsAt c env (ms j) s st g (ms (j + 1)) a) (lt : j < p)
    (under : BegunFrom c env ms p a h.act) :
    BegunFrom c env ms p a owner ∨
      (LaunchOnly prog r c env ms p a h.act ∧ (FrameNames.ofFrame g).home x = owner ∧
       FrameStep.Allocated (ms j) owner) := by
  induction path with
  | localAt eq _ => exact .inl (eq.symm ▸ under)
  | member previous edge early _ node none_ _ ih =>
    rcases begun_pred run under edge early with eq | before
    · subst a
      obtain ⟨rfl, _, rfl⟩ := begins_once run start lt edge early
      have le := Nat.le_of_lt early
      exact .inr ⟨.self, previous.lookup, begun_allocated (run.before le)
        (begun_at run le previous.descends (running_allocated edge.running)) (running_allocated edge.running)⟩
    · rcases ih before with local_ | ⟨chain, home, old⟩
      · exact .inl local_
      · exact .inr ⟨.step chain edge early node none_, home, old⟩

#print axioms classify

end BindingHome
end Kernel.CallProof
