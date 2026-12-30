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

theorem saved_ancestors {Z : Root → Prop} {D : Place → Prop}
    (kept : CallProof.KeptOutside Z D before after) (root : Z dest.root)
    (free : ∀ d, D d → ∀ q, q.covers dest = true → q ≠ dest → d.covers q = false)
    {p : Place} {a : Owned} {r : Path} (here : ownedAt before p = some a)
    (eq : dest = p.below r) (ne : r ≠ []) :
    ∃ b, ownedAt after p = some b ∧ HeadsAbove a b r := by
  subst dest
  have same (q : Place) (over : q.covers (p.below r) = true) (strict : q ≠ p.below r) :
      RowKept.SameHead (before.get? q) (after.get? q) :=
    kept.head (by rw [← (ov_covers_iff.mp over).1]; exact root) fun d hd => free d hd q over strict
  have diff : p ≠ p.below r := by
    intro e
    have paths : p.path = p.path ++ r := congrArg Place.path e
    exact ne (by simpa using paths.symm)
  have head := head_eq (same p (ov_covers_below p r) diff)
  rw [here, Option.map_some] at head
  obtain ⟨b, there, _⟩ := Option.map_eq_some_iff.mp head
  refine ⟨b, there, ?_⟩
  intro u pre strict
  have over : (p.below u).covers (p.below r) = true :=
    ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
  have unequal : p.below u ≠ p.below r :=
    fun e => strict (List.append_cancel_left (congrArg Place.path e))
  have stable := head_eq (same _ over unequal)
  unfold Place.below at stable
  rwa [ownedAt_suffix, ownedAt_suffix, here, there, Option.bind_some, Option.bind_some] at stable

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
