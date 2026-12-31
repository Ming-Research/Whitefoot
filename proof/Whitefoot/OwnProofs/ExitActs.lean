module

public import Whitefoot.OwnProofs.ExitExclusive
public import Whitefoot.OwnProofs.StackOrder

/-!
# Activations name one frame (#1584)

Two frames of a strand that have one activation are one frame
(`StackOrdered` of every strand of a reached machine), and a frame of one
strand has an activation of that strand (`FramesOwn`), so two
frames of a reached machine with one activation are one frame of one strand.
A root of a binding of a frame's activation is therefore the binding of that
frame alone, whichever strand's step names it.
-/

@[expose] public section


namespace Kernel
namespace ExitActs

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-- A frame older than another in a strand's stack has another activation. -/
theorem older_ne {store : Store} {younger older : List (Frame P)} {f g : Frame P}
    (h : StackOrdered store (younger ++ f :: older)) (hg : g ∈ older) : g.act ≠ f.act := by
  have out := h younger f older rfl
  simp only [olderFramesOutside, Bool.and_eq_true, List.all_eq_true] at out
  have := (out.2 g hg).1
  simpa using this

/-- Two frames of one strand with one activation are one frame. -/
theorem frames_eq {store : Store} {frames : List (Frame P)} (h : StackOrdered store frames)
    {g k : Frame P} (hg : g ∈ frames) (hk : k ∈ frames) (same : g.act = k.act) : g = k := by
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hg
  rw [hl] at hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨s, t, hs⟩ := List.append_of_mem hk
    have split : frames = s ++ k :: (t ++ g :: l₂) := by
      rw [hl, hs]
      simp
    rw [split] at h
    exact absurd same (older_ne h (List.mem_append_right _ List.mem_cons_self))
  · rcases List.mem_cons.mp hk with rfl | hk
    · rfl
    · rw [hl] at h
      exact absurd same.symm (older_ne h hk)

/-- Two frames of a reached machine's strands with one activation are one
frame of one strand. -/
theorem frames_unique {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {y z : Strand P} (hy : y ∈ m.strands)
    (hz : z ∈ m.strands) {g k : Frame P} (hg : g ∈ y.frames) (hk : k ∈ z.frames)
    (same : g.act = k.act) : y = z ∧ g = k := by
  have both := reached_inv1 reach.1 reach.2.2.1
  have own := both.2
  have ids := both.1.1
  have e : y.id = z.id := by
    have a1 := (own y hy g hg).1
    have a2 := (own z hz k hk).1
    rw [same] at a1
    exact a1.symm.trans a2
  have yz : y = z := by
    have h1 := strand?_of_nodup ids hy
    have h2 := strand?_of_nodup ids hz
    rw [e] at h1
    exact Option.some.inj (h1.symm.trans h2)
  subst yz
  exact ⟨rfl, frames_eq (StackOrder.atStrand reach hy) hg hk same⟩

end ExitActs
end Kernel
