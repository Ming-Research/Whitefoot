module

public import Whitefoot.DescribeProof.ReferentVersions.ReturnStores
public import Whitefoot.DescribeProof.Returns.ObservationSubtree

/-! # Isolated measure words during ordinary typed writes (#2263) -/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof

/-- A write covering the parent would either violate separation or
give a strictly shorter write on this very parameter. -/
theorem isolated_parent {T : Type} {body : Body T} {act : ActId} {entry : Store}
    {e : RowEntry} {z c p : Place} {keys : List Place} {j : Nat}
    (apart : ParameterWritesApart entry body act)
    (saved : entry.root? (.binding act (entryName e.path.param)) = some (.ref z keys))
    (mem : e ∈ body.row) (word : z.below e.path.below = c.below [j])
    (isolated : ∀ f ∈ body.row, f.cat = .writes → f.path.param = e.path.param →
      f.path.below <+: e.path.below → f.path.below = e.path.below)
    (under : ∃ q ∈ writeEntryPlaces entry body act, q.covers p = true) :
    p.covers c = false := by
  refine Bool.eq_false_iff.mpr fun hit => ?_
  obtain ⟨q, chosen, over⟩ := under
  obtain ⟨f, member, write, selected⟩ := WaitingKept.written_entry chosen
  have parent := ov_covers_trans over hit
  have covers := ov_covers_trans parent (ov_covers_below c [j])
  rw [← word] at covers
  by_cases same : f.path.param = e.path.param
  · rw [same, saved, heldRowPlaces_ref, List.mem_singleton] at selected
    subst q
    have pre : f.path.below <+: e.path.below :=
      (List.prefix_append_right_inj z.path).mp (ov_covers_iff.mp covers).2
    rw [isolated f member write same pre, word] at parent
    have lt : c.path.length < (c.below [j]).path.length := StoreEdits.below_lt
    exact (Nat.not_le_of_lt lt) (ov_covers_iff.mp parent).2.length_le
  have cut : CutPath e (.ref z keys) e.path.below (z.below e.path.below) := ⟨rfl, rfl⟩
  have clear := apart f member write e mem (Ne.symm same) q _ ⟨q, selected, ov_covers_refl q⟩
    (cut.under saved)
  simp [Place.overlaps, covers] at clear

end Kernel.ReferentVersions
