module

public import Whitefoot.DescribeProof.ReferentVersions.Replacements

/-!
# A loop overlay along one observation

The incoming version agrees with the capture at the cut and in shape
on the way there. Neither side has to reach the cut. If a child is
absent, comparison stops at that child.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof StateProof.CallWrites

variable {old input final : Owned} {q : Path}

/-- Compare one subtree and the shapes of its ancestors. -/
def ReadAlong (a b : Option Owned) (q : Path) : Prop :=
  (a.bind (·.at? q)) = b.bind (·.at? q) ∧
    ∀ p : Path, p <+: q → shapeAt a p = shapeAt b p

theorem ReadAlong.same (a : Option Owned) (q : Path) : ReadAlong a a q :=
  ⟨rfl, fun _ _ => rfl⟩

private theorem mix_shape {x y : Owned} (h : SameParts x y) (heap : x.heap? = y.heap?) :
    x.shape = y.shape := by
  cases h with
  | agg hp hp' _ _ _ eq =>
    have same : hp = hp' := Option.some.inj heap
    simp [Owned.shape, same, eq]
  | keyed => rfl

theorem ReadAlong.mixed (same : ReadAlong (some old) (some input) q) (mix : Mix old input final) :
    ReadAlong (some final) (some input) q := by
  have value : old.at? q = input.at? q := same.1
  refine ⟨(mix.at_same value).trans value, ?_⟩
  intro p pre
  have shape := same.2 p pre
  rw [shapeAt_some, shapeAt_some] at shape ⊢
  rcases mix.at p with eq | eq | ⟨a, b, c, ha, hb, hc, localMix⟩
  · rwa [eq]
  · rw [eq]
  rw [ha, hb] at shape
  rw [hc, hb]
  cases localMix with
  | left => exact shape
  | right => rfl
  | parts _ _ _ header heap _ _ _ =>
    have project (w : Owned) : w.heap? = w.shape.map Prod.fst := by cases w <;> rfl
    have alike : a.heap? = b.heap? := by
      rw [project, project, show a.shape = b.shape from Option.some.inj shape]
    have stored : c.heap? = b.heap? := heap.elim (·.trans alike) id
    rcases header with left | right
    · exact (congrArg some (mix_shape left (alike.trans stored.symm)).symm).trans shape
    · exact congrArg some (mix_shape right stored.symm).symm

end Kernel.ReferentVersions
