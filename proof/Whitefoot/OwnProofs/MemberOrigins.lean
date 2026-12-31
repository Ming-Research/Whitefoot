module

public import Whitefoot.CallProof.FrameMoves
public import Whitefoot.ConcurrencyProof.CleanupMachines
public import Whitefoot.ConcurrencyProof.StrandOrigins
public import Whitefoot.OwnProofs.MemberOrder

/-!
# The activations of a strand's stack, from its top down

A member runs in an origin one longer than its starter's, and a call runs in
its caller's origin under a later number. So origins do not grow longer down a
stack, and two activations with origins of one length are two of the same
origin, the later above, or the lower one is the first of another: a member
that waits for its turn. This orders the activations a member's return and a
launch pass over, whatever the origins of the strand's other members.
-/

@[expose] public section


namespace Kernel.InOrder

open Lineage

variable {C P : Type}

/-- Activation `b` can wait under activation `a` in one stack. -/
def Falls (a b : ActId) : Prop :=
  b.1.length ≤ a.1.length ∧
    (b.1.length = a.1.length → (b.1 = a.1 ∧ b.2 < a.2) ∨ (b.2 = 0 ∧ b.1 ≠ a.1))

/-- A later activation of the same origin stands above the same ones. -/
theorem Falls.raise {a a' b : ActId} (h : Falls a b) (org : a'.1 = a.1) (le : a.2 ≤ a'.2) : Falls a' b := by
  unfold Falls at h ⊢
  rw [org]
  refine ⟨h.1, fun eq => ?_⟩
  rcases h.2 eq with ⟨same, lt⟩ | other
  · exact .inl ⟨same, Nat.lt_of_lt_of_le lt le⟩
  · exact .inr other

section
variable [Code C P] {c : C} {env : Env} {u m : Machine P}

/-- A newly numbered activation of an allocated one's origin is a later one. -/
private theorem later {a b : ActId} (no : ¬ FrameStep.Allocated u a) (org : a.1 = b.1)
    (al : FrameStep.Allocated u b) : b.2 < a.2 := by
  rcases Nat.lt_or_ge b.2 a.2 with lt | le
  · exact lt
  · refine absurd ⟨?_, ?_⟩ no
    · rw [org]
      exact Nat.lt_of_le_of_lt le al.1
    · rw [org]
      exact al.2

private theorem moves {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P}
    (fresh : ∀ a, new a → ¬ FrameStep.Allocated u a) (old : (fs.map Frame.act).Pairwise Falls)
    (there : ∀ f ∈ fs, f.act.1 = f.origin ∧ FrameStep.Allocated u f.act)
    (here : ∀ f ∈ gs, f.act.1 = f.origin) (apart : (gs.map Frame.act).Nodup)
    (move : CallProof.Move c new fs md gs md') : (gs.map Frame.act).Pairwise Falls := by
  cases move with
  | still => exact old
  | leave => exact old
  | leaveNone => exact old
  | next => exact old
  | enter => exact old
  | ret => exact (List.pairwise_cons.mp old).2
  | @call f fs entry resume args dests act _ opened =>
    have old : (f.act :: fs.map Frame.act).Pairwise Falls := old
    have mine := there f List.mem_cons_self
    have org : act.1 = f.origin := here _ List.mem_cons_self
    have up : act.1 = f.act.1 := org.trans mine.1.symm
    have lt := later (fresh act opened) up mine.2
    change (act :: f.act :: fs.map Frame.act).Pairwise Falls
    refine List.pairwise_cons.mpr ⟨fun b hb => ?_, old⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨Nat.le_of_eq (congrArg List.length up.symm), fun _ => .inl ⟨up.symm, lt⟩⟩
    · exact ((List.pairwise_cons.mp old).1 b hb).raise up (Nat.le_of_lt lt)
  | @tail f fs entry args rel act _ opened =>
    have old : (f.act :: fs.map Frame.act).Pairwise Falls := old
    have mine := there f List.mem_cons_self
    have org : act.1 = f.origin := here _ List.mem_cons_self
    have up : act.1 = f.act.1 := org.trans mine.1.symm
    have lt := later (fresh act opened) up mine.2
    change (act :: fs.map Frame.act).Pairwise Falls
    exact List.pairwise_cons.mpr
      ⟨fun b hb => ((List.pairwise_cons.mp old).1 b hb).raise up (Nat.le_of_lt lt), (List.pairwise_cons.mp old).2⟩
  | @inOrder f fs members cells n gs _ all =>
    have old : (f.act :: fs.map Frame.act).Pairwise Falls := old
    have mine := (there f List.mem_cons_self).1
    have shape : ∀ a ∈ gs.map Frame.act, ∃ j, a = (f.origin ++ [j], 0) := by
      intro a ha
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      exact (all g hg).2.2.2.2
    rw [List.map_append] at apart ⊢
    refine List.pairwise_append.mpr ⟨?_, old, ?_⟩
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb ne => ?_) (List.nodup_append.mp apart).1
      obtain ⟨i, rfl⟩ := shape a ha
      obtain ⟨j, rfl⟩ := shape b hb
      refine ⟨?_, fun _ => .inr ⟨rfl, fun eq => ne (Prod.ext eq.symm rfl)⟩⟩
      simp
    · intro a ha b hb
      obtain ⟨j, rfl⟩ := shape a ha
      have le : b.1.length ≤ f.origin.length := by
        rw [← mine]
        rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.le_refl _
        · exact ((List.pairwise_cons.mp old).1 b hb).1
      have len : (f.origin ++ [j]).length = f.origin.length + 1 := List.length_append
      refine ⟨?_, fun eq => ?_⟩
      · change b.1.length ≤ (f.origin ++ [j]).length
        omega
      · change b.1.length = (f.origin ++ [j]).length at eq
        omega

/-- The activations of every strand's stack fall from its top down. -/
theorem descends (reach : Reaches c env (Machine.start c) m) :
    ∀ x ∈ m.strands, (x.frames.map Frame.act).Pairwise Falls := by
  refine reaches_invariant (c := c) (env := env)
    (fun m : Machine P => ∀ x ∈ m.strands, (x.frames.map Frame.act).Pairwise Falls) ?_ ?_ reach
  · intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact List.pairwise_singleton _ _
  · intro u v src path old step y mem
    rcases CallProof.step_moves step y mem with there | ⟨x, hx, ⟨move, _⟩ | born⟩
    · exact old y there
    · have lookX := strand?_of_nodup (distinct_of_reaches path).strands hx
      have after := path.tail step
      have lookY := strand?_of_nodup (distinct_of_reaches after).strands mem
      have inv := FrameStep.inv_reaches path (FrameStep.inv_start c)
      refine moves (fun _ opens => opens.1) (old x hx) (fun f hf => ⟨StrandOrigins.homes path _ _ lookX f hf, ?_⟩)
        (fun f hf => StrandOrigins.homes after _ _ lookY f hf) ?_ move
      · exact inv.acts _ (StrandOrigins.frameLive path lookX hf)
      · exact (List.nodup_append.mp (StrandOrigins.everyone after _ _ lookY).nodup).1
    · obtain ⟨_, _, _, g, _, one, _⟩ := born
      rw [one]
      exact List.pairwise_singleton _ _

end

end Kernel.InOrder
