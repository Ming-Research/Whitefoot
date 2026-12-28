import Whitefoot.StateProof.Follows
import Whitefoot.StateProof.CallWrites

/-!
# The parts a version takes from a returning call (part L8, #2187)

A call can write several places at once. At or below a written path the
version takes the returned value. Above it both the version and the store
keep the aggregate's node. Beside it even a leaf keeps its value. The only
further differences allowed are those under another writable referent.
-/

namespace Kernel.DescribeProof.ReturnVersions

open StateProof StateProof.CallWrites StateProof.FollowsProof

private theorem node_of_shape {a b : Option Owned} (same : a.map Owned.shape = b.map Owned.shape)
    (agg : (b.map Owned.shape).join.isSome = true) : a.map Owned.node = b.map Owned.node := by
  cases b with
  | none => cases agg
  | some b =>
    cases b <;> try cases agg
    cases a with
    | none => cases same
    | some a =>
      cases a <;> simp_all [Owned.shape, Owned.node]

private theorem store_node {W : Place → Prop} {s t : Store} (changed : Changed W s t)
    {z : Place} (off : ∀ p, W p → p.covers z = false) :
    (ownedAt t z).map Owned.node = (ownedAt s z).map Owned.node := by
  by_cases above : ∃ p, W p ∧ z.covers p = true
  · obtain ⟨p, mem, cov⟩ := above
    have ne : z ≠ p := by
      rintro rfl
      have bad := off z mem
      rw [StateProof.covers_self] at bad
      cases bad
    obtain ⟨_, _, _, _, before, after, len⟩ := changed.above p mem z cov ne off
    rw [before, after]
    simp only [Option.map_some, Owned.node, len]
  · rw [changed.value fun p mem => ?_]
    unfold Place.overlaps
    rw [off p mem, Bool.false_or]
    exact Bool.eq_false_iff.mpr fun h => above ⟨p, mem, h⟩

variable {W F : Place → Prop} {Q : Path → Prop} {s t : Store} {c : Held} {free : Path → Bool}

/-- The node outside this root's written parts still agrees unless another
root wrote through a place that admits a difference here. -/
theorem outside (paths : OwnPaths W Q F c) (changed : Changed W s t)
    (other : ∀ x z, placeOf c x = some z → ∀ p, F p → p.covers z = true → free x = true)
    {old : Option Owned} (before : contentsFollow free old (captureContents s c) = true)
    (x : Path) (off : ∀ q, Q q → ¬ q <+: x) :
    (∃ r, r <+: x ∧ free r = true) ∨ nodeAt old x = nodeAt (captureContents t c) x := by
  by_cases allowed : free x = true
  · exact .inl ⟨x, List.prefix_refl _, allowed⟩
  have same : nodeAt (captureContents t c) x = nodeAt (captureContents s c) x := by
    refine node_of_place fun z below => store_node changed fun p mem => Bool.eq_false_iff.mpr fun cov => ?_
    have place : placeOf c x = some z := by cases c <;> cases x <;> exact below
    rcases paths.split p mem with ⟨q, hq, at_⟩ | h
    · exact off q hq (placeOf_order paths.apart at_ place cov)
    · exact allowed (other x z place p h cov)
  rw [same]
  exact follow_iff.mp before x

/-- Take the outermost written part even if a nested write names a
descendant the call has removed. -/
theorem mixed (paths : OwnPaths W Q F c) (changed : Changed W s t)
    (other : ∀ x z, placeOf c x = some z → ∀ p, F p → p.covers z = true → free x = true)
    {w p m : Owned} (before : contentsFollow free (some w) (captureContents s c) = true)
    (after : captureContents t c = some p) (parts : Mixed Q w p m) (due : ∀ q, Q q → Due Q w p q) :
    contentsFollow free (some m) (captureContents t c) = true := by
  refine follow_iff.mpr fun x => ?_
  by_cases inside : ∃ q, Q q ∧ q <+: x
  · obtain ⟨q, mem, le⟩ := inside
    obtain ⟨r, hr, pref, first⟩ := outermost q.length q (Nat.le_refl _) mem
    right
    rw [after]
    exact congrArg (Option.map Owned.node) (parts.under r x hr (due r hr first) (pref.trans le))
  have off : ∀ q, Q q → ¬ q <+: x := fun q mem le => inside ⟨q, mem, le⟩
  have old : nodeAt (some m) x = nodeAt (some w) x := by
    by_cases above : ∃ q, Q q ∧ x <+: q
    · obtain ⟨q, mem, le⟩ := above
      obtain ⟨r, hr, pref, first⟩ := outermost q.length q (Nat.le_refl _) mem
      have xr := (List.prefix_or_prefix_of_prefix le pref).resolve_right (off r hr)
      exact node_of_shape (parts.above x off)
        (((due r hr first).above x xr (fun eq => off r hr (by rw [eq]; exact List.prefix_refl _))).2)
    · exact congrArg (Option.map Owned.node) (parts.beside x fun q mem =>
        ⟨off q mem, fun le => above ⟨q, mem, le⟩⟩)
  rw [old]
  exact outside paths changed other before x off

end Kernel.DescribeProof.ReturnVersions
