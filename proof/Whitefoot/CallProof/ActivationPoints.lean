module

public import Whitefoot.CallProof.FrameMoves
public import Whitefoot.CallProof.Standing
public import Whitefoot.ConcurrencyProof.JoinsOwed

/-!
# What the points of one activation share

A row of an activation goes on at a point that has what the row's own point has
(`Owing.Keeps.on`), and a step begins no activation there already was. So what
the points of a code's rows keep holds of each point an activation comes to,
once it holds of one (`path_facing`): of a source's code, the function.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel
namespace CallProof

variable {C P K : Type} [Code C P] {c : C} {env : Env} {new : ActId → Prop} {act : ActId} {T G : P → Prop}
  {w : Owing P K} {m n : Machine P}

omit [Code C P] in
theorem next_onward (md : Mode P) : next? md = md.onward := by cases md <;> rfl

/-- Each frame of the activation is at a point where `T` holds. -/
def Facing (T : P → Prop) (act : ActId) (fs : List (Frame P)) : Prop := ∀ g ∈ fs, g.act = act → T g.point

/-- A move of a strand that begins no frame of the activation keeps what its
points have, where each row does. -/
theorem move_facing {fs gs : List (Frame P)} {md md' : Mode P} (move : Move c new fs md gs md')
    (on : ∀ f ∈ fs, ∀ ctl, Ends c f ctl → ∀ n ∈ ctl.continuations, T f.point → T n)
    (fresh : ∀ a, new a → a ≠ act) (h : Facing T act (facingOf (next? md) fs)) :
    Facing T act (facingOf (next? md') gs) := by
  cases move with
  | still same _ _ =>
    rw [same]
    exact h
  | leave goes =>
    rw [goes] at h
    exact h
  | leaveNone => exact fun _ mem => absurd mem List.not_mem_nil
  | @next f fs _ _ _ ends there =>
    have h : Facing T act (f :: fs) := h
    intro g mem own
    rcases List.mem_cons.1 mem with rfl | mem
    · exact on f List.mem_cons_self _ ends _ there (h f List.mem_cons_self own)
    · exact h g (List.mem_cons_of_mem _ mem) own
  | @enter f fs _ _ _ _ _ ends there goes _ _ _ =>
    have h : Facing T act (f :: fs) := h
    rw [goes]
    intro g mem own
    rcases List.mem_cons.1 mem with rfl | mem
    · exact on f List.mem_cons_self _ ends _ there (h f List.mem_cons_self own)
    · exact h g (List.mem_cons_of_mem _ mem) own
  | @call f fs _ _ _ _ _ ends begun =>
    have h : Facing T act (f :: fs) := h
    intro g mem own
    rcases List.mem_cons.1 mem with rfl | mem
    · exact absurd own (fresh _ begun)
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact on f List.mem_cons_self _ ends _ (List.mem_singleton.2 rfl) (h f List.mem_cons_self own)
      · exact h g (List.mem_cons_of_mem _ mem) own
  | @inOrder f fs _ _ _ _ ends all =>
    have h : Facing T act (f :: fs) := h
    intro g mem own
    rcases List.mem_append.1 mem with mem | mem
    · exact absurd own (fresh _ (all g mem).2.2.1)
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact on f List.mem_cons_self _ ends _ (List.mem_singleton.2 rfl) (h f List.mem_cons_self own)
      · exact h g (List.mem_cons_of_mem _ mem) own
  | @ret f _ _ _ =>
    have h : Facing T act (f :: _) := h
    exact fun g mem => h g (List.mem_cons_of_mem _ mem)
  | @tail f fs _ _ _ _ _ begun =>
    have h : Facing T act (f :: fs) := h
    intro g mem own
    rcases List.mem_cons.1 mem with rfl | mem
    · exact absurd own (fresh _ begun)
    · exact h g (List.mem_cons_of_mem _ mem) own

theorem step_facing (rows : w.Kept c G) (settle : RowsSettle c G) (stays : ∀ p q, w.near p q → T p → T q)
    {src : StepSource} (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (alloc : FrameStep.Allocated m act) (h : ∀ y ∈ m.strands, Facing T act y.facing) :
    ∀ y ∈ n.strands, Facing T act y.facing := by
  have points := SourceStops.settled settle reach
  have fresh : ∀ x b, Opens m src x b → b ≠ act := fun x b opened same => opened.1 (same ▸ alloc)
  intro y mem
  rcases step_moves step y mem with old | ⟨x, there, ⟨move, _⟩ | born⟩
  · exact h y old
  · have before : Facing T act (facingOf (next? x.mode) x.frames) := by
      rw [next_onward]
      exact h x there
    have after := move_facing move (fun f hf ctl ends n at_ held => by
      obtain ⟨r, store, store', events, row⟩ := ends
      have keeps := own_execRow_finishes r (rows.rows _ _ ((points x there).1 f hf)) row
      exact stays _ _ (Owing.Keeps.on keeps n at_) held) (fresh x) before
    rw [next_onward] at after
    exact after
  · obtain ⟨run, _, _, g, _, single, _, begun, _⟩ := born
    intro k mem own
    rw [Owing.facing_run run, single] at mem
    obtain rfl := List.mem_singleton.1 mem
    exact absurd own (fresh x _ begun)

/-- What the points of a code's rows keep holds of each point an activation
comes to after one it holds of. -/
theorem path_facing (rows : w.Kept c G) (settle : RowsSettle c G) (stays : ∀ p q, w.near p q → T p → T q)
    (reach : Reaches c env (Machine.start c) m) (path : Reaches c env m n) (alloc : FrameStep.Allocated m act)
    (h : ∀ y ∈ m.strands, Facing T act y.facing) : ∀ y ∈ n.strands, Facing T act y.facing := by
  induction path with
  | refl => exact h
  | step m m' n src step _ ih =>
    exact ih (reach.tail step) (FrameReach.allocated_grows (FrameReach.struct_reaches reach).inv step alloc)
      (step_facing rows settle stays reach step alloc h)

omit [Code C P] in
/-- A frame a strand faces is one of its frames, but for the point. -/
theorem facing_frame {y : Strand P} {g : Frame P} (mem : g ∈ y.facing) : ∃ k ∈ y.frames, k.act = g.act := by
  unfold Strand.facing at mem
  cases on : y.mode.onward with
  | none =>
    rw [on] at mem
    exact ⟨g, mem, rfl⟩
  | some p =>
    rw [on] at mem
    cases frames : y.frames with
    | nil =>
      rw [frames] at mem
      cases mem
    | cons f fs =>
      rw [frames] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨f, List.mem_cons_self, rfl⟩
      · exact ⟨g, List.mem_cons_of_mem _ mem, rfl⟩

end CallProof
end Kernel
