import Whitefoot.CallProof.OutsideKept
import Whitefoot.DescribeProof.Returns.FirstTarget
import Whitefoot.DescribeProof.WaysKept.Paths

/-!
# A saved walk beside edits to the caller's store
-/

namespace Kernel.DescribeProof.Returns

open StateProof StateProof.Writes WaysKept

variable {σ : StateSetting} {before after : Store} {dest : Place} {idx : String → Option Int}
  {ty : σ.Ty} {h : Held} {path : SPath}

/-- Recover the route using only strict ancestors. The last step can
end at a vacant part. The slot premise concerns each actual offset,
even when the length of the containing window has changed. -/
theorem saved_walk_of_edits {Z : Root → Prop} {D : Place → Prop}
    (kept : CallProof.KeptOutside Z D before after) (root : Z dest.root)
    (free : ∀ d, D d → ∀ q, q.covers dest = true → q ≠ dest → d.covers q = false)
    (slots : ∀ p el tp tail a b r, WalkStart σ idx ty h path p el tail →
      ownedAt before p = some a → ownedAt after p = some b →
      walkPath σ idx a el tail = some (r, tp) → dest = p.below r → tail ≠ [] → SlotsAbove σ el a b r)
    (leaf : ∀ p a r, ownedAt before p = some a → dest = p.below r → r ≠ [] →
      (a.at? r).isSome = true → (ownedAt after dest).isSome = true ∨ ReferencesSelect.room a r = true) :
    SavedWalk σ before after idx ty h path dest := by
  intro p el tp tail a r start here walk eq nonempty
  have ne := walk_ne_nil nonempty walk
  obtain ⟨b, there, heads⟩ := saved_ancestors kept root free here eq ne
  refine ⟨b, there, heads, slots p el tp tail a b r start here there walk eq nonempty, ?_⟩
  intro present
  rcases leaf p a r here eq ne present with live | room
  · left
    rw [eq] at live
    unfold Place.below at live
    rwa [ownedAt_suffix, there, Option.bind_some] at live
  · exact .inr room

end Kernel.DescribeProof.Returns
