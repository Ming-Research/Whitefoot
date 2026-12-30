import Whitefoot.OwnProofs.MemberRows

/-!
# The stack seen by the ownership induction

While a member runs, the starter's result places and unjoined children
belong to the one frame that speaks for the activation. The member supplies
the point and origin. Keeping the queued frames in the point lets the
valuation recover the machine's exact stack, including in a called function.
-/

namespace Kernel.InOrder

variable {P Ty : Type}

/-- A frame that executes its own statements. -/
def own (f : Frame P) : Frame (Point P) :=
  { point := .own f.point, act := f.act, dests := f.dests, children := f.children, origin := f.origin, windows := f.windows }

/-- The frame of the execution that supplies the statement. The points
between two boundaries are internal to the induction and have no
corresponding running row. -/
def original (f : Frame (Point P)) : Frame P :=
  match f.point with
  | .own p | .launching p _ | .moving p _ _ =>
    { point := p, act := f.act, dests := f.dests, children := f.children, origin := f.origin, windows := f.windows }
  | .member p a _ | .returning p a _ => { point := p, act := a, origin := f.origin, windows := f.windows }

/-- All frames saved behind the member, through the starter. -/
def behind : Point P → List (Frame P)
  | .member _ _ fs | .returning _ _ fs => fs
  | _ => []

def expand (g : Frame (Point P)) : List (Frame P) := original g :: behind g.point

def restore (fs : List (Frame (Point P))) : List (Frame P) := fs.flatMap expand

variable [PointReading P]

/-- A member that is about to make its call or is waiting at the empty
return. Its own activation holds only the private reference arguments. -/
def represent (n : NodeMap P Ty) (f : Frame P) (g : Frame (Point P)) : Frame (Point P) :=
  let pt := if (n.memberEnd f.point).isSome then Point.returning f.point f.act (expand g)
    else Point.member f.point f.act (expand g)
  { g with point := pt, act := f.readAct, origin := f.origin, windows := f.windows }

/-- Put a frame above a stack already read. An ordinary caller stays
separate. Only a member with neither destinations nor children can stand
for the activation of the next frame. -/
def push (n : NodeMap P Ty) (f : Frame P) : List (Frame (Point P)) → List (Frame (Point P))
  | [] => [own f]
  | g :: rest =>
    if f.act != f.readAct && f.readAct == g.act && f.dests.isEmpty && f.children.isEmpty then
      represent n f g :: rest
    else own f :: g :: rest

def stack (n : NodeMap P Ty) (fs : List (Frame P)) : List (Frame (Point P)) :=
  fs.foldr (push n) []

theorem expand_represent (n : NodeMap P Ty) (f : Frame P) (g : Frame (Point P))
    (ds : f.dests = []) (cs : f.children = []) : expand (represent n f g) = f :: expand g := by
  cases f
  dsimp only at ds cs
  subst_vars
  unfold represent
  split <;> rfl

theorem restore_push (n : NodeMap P Ty) (f : Frame P) (gs : List (Frame (Point P))) :
    restore (push n f gs) = f :: restore gs := by
  cases gs with
  | nil => rfl
  | cons g rest =>
    simp only [push]
    split
    · rename_i paired
      simp only [Bool.and_eq_true, List.isEmpty_iff] at paired
      simp only [restore, List.flatMap_cons, expand_represent n f g paired.1.2 paired.2, List.cons_append]
    · rfl

/-- A valuation of the execution can read the stack without any change
of activation numbers, points, destinations or pending children. -/
theorem restore_stack (n : NodeMap P Ty) (fs : List (Frame P)) : restore (stack n fs) = fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change restore (push n f (stack n fs)) = _
    rw [restore_push, ih]

theorem own_push (n : NodeMap P Ty) (f : Frame P) (gs : List (Frame (Point P))) (same : f.readAct = f.act) :
    push n f gs = own f :: gs := by
  cases gs <;> simp [push, same]

/-- No frame of a stack of the execution is between two boundaries. -/
theorem stack_still (n : NodeMap P Ty) (fs : List (Frame P)) :
    ∀ g ∈ stack n fs, ∀ p u w, g.point ≠ .moving p u w := by
  induction fs with
  | nil => exact fun _ mem => absurd mem List.not_mem_nil
  | cons f fs ih =>
    intro g mem p u w
    change g ∈ push n f (stack n fs) at mem
    cases tail : stack n fs with
    | nil =>
      rw [tail] at mem
      obtain rfl := List.mem_singleton.mp mem
      exact fun h => by cases h
    | cons y ys =>
      rw [tail] at ih
      rw [tail, push] at mem
      split at mem
      · rcases List.mem_cons.mp mem with rfl | below
        · unfold represent
          dsimp only
          split <;> exact fun h => by cases h
        · exact ih g (List.mem_cons_of_mem _ below) p u w
      · rcases List.mem_cons.mp mem with rfl | below
        · exact fun h => by cases h
        · exact ih g below p u w

/-- When a member replaces the frame below it, a caller waiting on the
starter still sees the same destinations. -/
theorem member_push (n : NodeMap P Ty) (f : Frame P) (g : Frame (Point P)) (gs : List (Frame (Point P)))
    (different : f.act ≠ f.readAct) (same : f.readAct = g.act) (ds : f.dests = []) (cs : f.children = []) :
    push n f (g :: gs) = represent n f g :: gs := by
  rw [push, ite_eq_left]
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr different, beq_iff_eq.mpr same⟩,
      List.isEmpty_iff.mpr ds⟩, List.isEmpty_iff.mpr cs⟩

theorem starter_mem {n : NodeMap P Ty} {b : Body Ty} {fn : Nat} {starter : Frame P} {next : P}
    {prev : Node Ty} {fs : List (Frame P)} (queue : MemberControl.Queued b fn n starter next prev fs) :
    { starter with point := next } ∈ fs := by
  induction queue with
  | done => exact List.mem_cons_self
  | member _ _ _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Each nonempty queue speaks for its starter exactly once, and the
caller's frames below the group are unchanged. -/
theorem queued_stack {n : NodeMap P Ty} {b : Body Ty} {fn : Nat} {starter : Frame P} {next : P}
    {prev : Node Ty} {fs : List (Frame P)} (queue : MemberControl.Queued b fn n starter next prev fs)
    (distinct : (fs.map Frame.act).Nodup) (rest : List (Frame P)) :
    ∃ g, stack n (fs ++ rest) = g :: stack n rest ∧ g.act = starter.act ∧
      g.dests = starter.dests ∧ g.children = starter.children ∧ expand g = fs := by
  induction queue with
  | done edge same =>
    refine ⟨own { starter with point := next }, ?_, rfl, rfl, rfl, rfl⟩
    exact own_push n _ (stack n rest) same
  | @member prev node f fs edge same ds cs atNode call tail ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨g, stackEq, act, dests, children, expands⟩ := ih distinct.2
    have ne : f.act ≠ f.readAct :=
      fun eq => distinct.1 (List.mem_map.mpr ⟨_, starter_mem tail, (eq.trans same).symm⟩)
    refine ⟨represent n f g, ?_, same, dests, children, ?_⟩
    · change push n f (stack n (fs ++ rest)) = _
      rw [stackEq, member_push n f g _ ne (same.trans act.symm) ds cs]
    · rw [expand_represent n f g ds cs, expands]

end Kernel.InOrder
