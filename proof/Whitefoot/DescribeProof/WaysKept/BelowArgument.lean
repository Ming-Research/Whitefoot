module

public import Whitefoot.DescribeProof.HeldReferences.Returns
public import Whitefoot.DescribeProof.HeldReferences.WriteTyped
public import Whitefoot.DescribeProof.WaysKept.Occupancy

/-!
# A surviving reference below a written argument [TYPE-12, REF-2]

What a typed value holds where steps of its type lead has their type (`leads_typed`),
also after a call, since a reference that is still valid keeps the tags above what it
refers to (`below_argument`).
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof.HeldReferences (leads_typed)
open DescribeProof.ReferencesSelect (leads_congr tagsAt_owned)

variable {σ : StateSetting}

/-- The caller's path needs only the tags above its target. The
argument itself can have changed throughout the call. -/
theorem below_argument (laws : StateLaws σ)
    {s last : Store} {held : Held} (heads : HeadsKept s last held)
    {p q z : Place} {ty el : σ.Ty} {a c : Owned} (mem : z ∈ heldPlaces held)
    (over : q.covers z = true)
    (led : LedFrom σ s p ty q el) (value : ownedAt last p = some a) (typed : σ.typed a ty = true)
    (found : ownedAt last q = some c) : σ.typed c el = true := by
  obtain ⟨path, rfl, way⟩ := led
  have same : TypeLeads σ (tagsAt last p) ty path el := by
    refine leads_congr way fun d pre ne => ?_
    have above : (p.below d).covers (p.below path) = true :=
      ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩
    refine heads.tags _ mem (p.below d) (ov_covers_trans above over) fun same => ne ?_
    have eq := covers_antisymm above (by rw [same]; exact over)
    have paths : p.path ++ d = p.path ++ path := congrArg Place.path eq
    exact List.append_cancel_left paths
  unfold Place.below at found
  rw [StateProof.ownedAt_suffix, value, Option.bind_some] at found
  exact leads_typed laws same (tagsAt_owned value) typed found

open DescribeProof DescribeProof.Formed StateProof.Extend

end Kernel.WaysKept
