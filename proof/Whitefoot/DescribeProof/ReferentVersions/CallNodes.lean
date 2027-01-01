module

public import Whitefoot.StateProof.Follows
public import Whitefoot.StateProof.CallWrites

/-! # Nodes preserved by a completed call [STATE-5]

A change beneath a keyed parent preserves its default. A change
beneath an aggregate preserves its tag, storage kind and length.
-/

@[expose] public section

namespace Kernel.DescribeProof.ReturnVersions

open StateProof StateProof.CallWrites StateProof.FollowsProof

theorem node_of_shape {a b : Option Owned} (same : a.map Owned.writeShape = b.map Owned.writeShape)
    (agg : (b.map Owned.writeShape).join.isSome = true) : a.map Owned.node = b.map Owned.node := by
  cases b with
  | none => cases agg
  | some b =>
    cases a with
    | none => cases same
    | some a =>
      cases b <;> cases a <;> simp_all [Owned.writeShape, Owned.node]

theorem store_node {W : Place → Prop} {s t : Store} (changed : Changed W s t)
    {z : Place} (off : ∀ p, W p → p.covers z = false) :
    (ownedAt t z).map Owned.node = (ownedAt s z).map Owned.node := by
  by_cases above : ∃ p, W p ∧ z.covers p = true
  · obtain ⟨p, mem, cov⟩ := above
    have ne : z ≠ p := by
      rintro rfl
      have bad := off z mem
      rw [StateProof.covers_self] at bad
      cases bad
    rcases changed.above p mem z cov ne off with
      ⟨_, _, _, _, before, after, len⟩ | ⟨_, _, before, after, len⟩ <;>
      simp only [before, after, Option.map_some, Owned.node, len]
  · rw [changed.value fun p mem => ?_]
    unfold Place.overlaps
    rw [off p mem, Bool.false_or]
    exact Bool.eq_false_iff.mpr fun h => above ⟨p, mem, h⟩

/-- The change preserves a parent above the outermost write, and
keeps the whole subtree beside the writes. -/
theorem mixed_node {Q : Path → Prop} {w p m : Owned} (parts : Mixed Q w p m)
    (due : ∀ q, Q q → Due Q w p q) (x : Path) (off : ∀ q, Q q → ¬ q <+: x) :
    nodeAt (some m) x = nodeAt (some w) x := by
  by_cases above : ∃ q, Q q ∧ x <+: q
  · obtain ⟨q, mem, le⟩ := above
    obtain ⟨r, hr, pref, first⟩ := outermost q.length q (Nat.le_refl _) mem
    have xr := (List.prefix_or_prefix_of_prefix le pref).resolve_right (off r hr)
    exact node_of_shape (parts.parents x off)
      (((due r hr first).above x xr (fun eq => off r hr (by rw [eq]; exact List.prefix_refl _))).2)
  · exact congrArg (Option.map Owned.node) (parts.beside x fun q mem =>
      ⟨off q mem, fun le => above ⟨q, mem, le⟩⟩)

end Kernel.DescribeProof.ReturnVersions
