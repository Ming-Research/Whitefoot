import Whitefoot.DescribeProof.WaysKept.CallerContents

/-!
# A surviving reference below a written argument [TYPE-12, REF-2]

The typed value is in the callee's end store. Only its descendant
covered by a write is necessarily copied to the return arrival. Follow
the steps inside the end store before using that equality.
-/

namespace Kernel.WaysKept

open DescribeProof.ReferencesSelect (leads_congr tagsIn_below tagsAt_owned)

variable {σ : StateSetting}

/-- The counterpart of slots_typed at a key. The slot need not have
a logical index in the setting's subscript operation. -/
def EntriesTypedAt (σ : StateSetting) : Prop :=
  ∀ (ty el : σ.Ty) (a c : Owned) (k : Nat), σ.typed a ty = true → σ.entry ty = some el →
    a.at? (σ.toRelSetting.slotPath ty k) = some c → σ.typed c el = true

theorem step_typed (laws : StateLaws σ) (entries : EntriesTypedAt σ)
    {ty el : σ.Ty} {a c : Owned} {q : Path} (typed : σ.typed a ty = true)
    (step : TypeStep σ a.tag? ty q el) (found : a.at? q = some c) : σ.typed c el = true := by
  cases step with
  | field f i _ field =>
    exact laws.parts (fun _ => none) a ty [.field f] [i] el c typed
      (by simp [walkPath, field, found]) found
  | payload vn f vs i _ variants field tag index =>
    exact laws.parts (fun _ => none) a ty [.payload vn f] [i] el c typed
      (by simp [walkPath, variants, field, tag, index, found]) found
  | slot k _ element => exact laws.slots_typed ty el a c k typed element found
  | entry k _ entry => exact entries ty el a c k typed entry found

/-- A physical path may pass through an occupied slot for which there
is no successful walkPath at the end of the call. -/
theorem path_typed (laws : StateLaws σ) (entries : EntriesTypedAt σ)
    {tags : Path → Option Nat} {ty el : σ.Ty} {q : Path} (way : TypeLeads σ tags ty q el)
    {a c : Owned} (agree : tags = tagsIn a) (typed : σ.typed a ty = true)
    (found : a.at? q = some c) : σ.typed c el = true := by
  induction way generalizing a with
  | nil =>
    obtain rfl : a = c := Option.some.inj found
    exact typed
  | cons t q mid _ step _ ih =>
    rw [agree] at step
    rw [ov_at?_append] at found
    obtain ⟨b, here, there⟩ := Option.bind_eq_some_iff.mp found
    exact ih (a := b) (by rw [agree]; exact tagsIn_below here) (step_typed laws entries typed step here) there

/-- The caller's path needs only the tags above its target. The
argument itself can have changed throughout the call. -/
theorem below_argument (laws : StateLaws σ) (entries : EntriesTypedAt σ)
    {s last : Store} {held : Held} (heads : HeadsKept s last held)
    {p q : Place} {ty el : σ.Ty} {a c : Owned} (mem : q ∈ heldPlaces held)
    (led : LedFrom σ s p ty q el) (value : ownedAt last p = some a) (typed : σ.typed a ty = true)
    (found : ownedAt last q = some c) : σ.typed c el = true := by
  obtain ⟨path, rfl, way⟩ := led
  have same : TypeLeads σ (tagsAt last p) ty path el := by
    refine leads_congr way fun d pre ne => heads.tags _ mem (p.below d)
      (ov_covers_iff.mpr ⟨rfl, (List.prefix_append_right_inj p.path).mpr pre⟩) fun eq => ne ?_
    have paths : p.path ++ d = p.path ++ path := congrArg Place.path eq
    exact List.append_cancel_left paths
  unfold Place.below at found
  rw [StateProof.ownedAt_suffix, value, Option.bind_some] at found
  exact path_typed laws entries same (tagsAt_owned value) typed found

end Kernel.WaysKept
